//! The Multiplexer is responsible for multiplexing the input data and returning the appropriate event to the Round State Machine.
//!
//! The table below describes the input to the Multiplexer and the output events to the Round State Machine.
//!
//! The input data is:
//! - Proposals from the Driver.
//! - The output events from the Vote Keeper.
//! - The step change from the Round State Machine.
//!
//! The table below shows the result of multiplexing an input, result that is sent as input to the round state machine, expected effects the tendermint algorithm condition.
//! Looking at the first entry as an example:
//! - If a proposal is received and a quorum of precommits exists, then the `PropAndPrecommitValue` input (L49) is sent to the round state machine.
//!   The round state machine will move to `commit` step, return the `decide(v)` to the driver.
//! - If a vote is received and as a result a quorum of precommits is reached, and if a valid proposal is present, then the same as above happens
//!
//!
//! | Step            | Vote Keeper Threshold | Proposal        | Multiplexed Input to Round SM   | New Step        | Algo Clause    | Output                             |
//! |---------------- | --------------------- | --------------- |---------------------------------| ---------       | -------------- | ---------------------------------- |
//! | any             | PrecommitValue(v)     | Proposal(v)     | PropAndPrecommitValue           | commit          | L49            | decide(v)                          |
//! | any             | PrecommitAny          | \*              | PrecommitAny                    | any (unchanged) | L47            | sch\_precommit\_timer              |
//! | propose         | none                  | InvalidProposal | InvalidProposal                 | prevote         | L22, L26       | prevote\_nil                       |
//! | propose         | none                  | Proposal        | Proposal                        | prevote         | L22, L24       | prevote(v)                         |
//! | propose         | PolkaPrevious(v, vr)  | InvalidProposal | InvalidProposalAndPolkaPrevious | prevote         | L28, L33       | prevote\_nil                       |
//! | propose         | PolkaPrevious(v, vr)  | Proposal(v,vr)  | ProposalAndPolkaPrevious        | prevote         | L28, L30       | prevote(v)                         |
//! | prevote         | PolkaNil              | \*              | PolkaNil                        | precommit       | L44            | precommit\_nil                     |
//! | prevote         | PolkaValue(v)         | Proposal(v)     | ProposalAndPolkaCurrent         | precommit       | L36, L37       | (set locked and valid)precommit(v) |
//! | prevote         | PolkaAny              | \*              | PolkaAny                        | prevote         | L34            | prevote timer                      |
//! | precommit       | PolkaValue(v)         | Proposal(v)     | ProposalAndPolkaCurrent         | precommit       | L36, L42       | (set valid)                        |
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, vote_applied};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::state::*;
use super::proposal_keeper::*;
use super::model::*;
use super::coupling::*;
use super::settled::*;
use super::arrivals::*;
use super::claims::*;
use super::driver::Driver;
use crate::protocol::Tendermint::node as n;

verus! {

impl<Ctx: Context> Driver<Ctx> {
    /// Process a received proposal relative to the current state of the round, considering
    /// its validity and performing various checks to determine the appropriate round input action.
    ///
    /// This is needed because, depending on the step we are at when we receive the proposal,
    /// and the amount of votes we received for various values (or nil), we need to feed
    /// different inputs to the round state machine, instead of a plain proposal.
    ///
    /// For example, if we have a proposal for a value, and we have a quorum of precommits
    /// for that value, then we need to feed the round state machine a `ProposalAndPrecommitValue`
    /// input instead of a plain `Proposal` input.
    ///
    /// The method follows these steps:
    ///
    /// 1. Check that there is an ongoing round, otherwise return `None`
    ///
    /// 2. If the proposal is invalid, the method follows these steps:
    ///    a. If we are at propose step and the proposal's proof-of-lock (POL) round is `Nil`, return
    ///       `RoundInput::InvalidProposal`.
    ///    b. If we are at propose step and there is a polka for a prior-round proof-of-lock (POL),
    ///       return `RoundInput::InvalidProposalAndPolkaPrevious`.
    ///    c. For other steps or if there is no prior-round POL, return `None`.
    ///
    /// 3. If a quorum of precommit votes is met for the proposal's value, or a
    ///    commit certificate is stored for it, return
    ///    `RoundInput::ProposalAndPrecommitValue` including the proposal.
    ///
    /// 4. If the proposal is for a different round than the current one, return `None`.
    ///
    /// 5. If a matching polka is present for the proposal's value and (current) round and we are beyond the prevote step,
    ///    return `RoundInput::ProposalAndPolkaCurrent`, including the proposal.
    ///
    /// 6. If we are at the propose step, and a matching polka exists for the proposal's value and POL round,
    ///    return `RoundInput::ProposalAndPolkaPrevious`, including the proposal.
    ///
    /// 7. If none of the above conditions are met, simply wrap the proposal in
    ///    `RoundInput::Proposal` and return it.
    // [port, T1, T8, T11]
    pub(crate) fn multiplex_proposal(&self, proposal: Proposal<Ctx>, validity: Validity) -> (r: Option<RoundInput<Ctx>>)
        requires self.keepers_ok(), proposal.height == self.round_state.height,
        ensures r == mux_prop::<Ctx>(self.vote_keeper, self.round_state, proposal, validity),
    {
        // Should only receive proposals for our height.
        assert(self.round_state.height == proposal.height);

        // Check that there is an ongoing round
        if self.round_state.round.is_nil() {
            return None;
        }

        // Determine if there is a polka for a previous round from the vote keeper
        let polka_previous = proposal.pol_round().is_defined()
            && proposal.pol_round().lt(&self.round_state.round)
            && self.vote_keeper.is_threshold_met(&proposal.pol_round(), VoteType::Prevote, Threshold::Value(proposal.value().id()));

        // Handle invalid proposal
        if !validity.is_valid() {
            if self.round_state.step == Step::Propose {
                if proposal.pol_round().is_nil() {
                    // L26
                    return Some(RoundInput::InvalidProposal);
                } else if polka_previous {
                    // L32
                    return Some(RoundInput::InvalidProposalAndPolkaPrevious(proposal));
                } else {
                    return None;
                }
            } else {
                return None;
            }
        }

        // We have a valid proposal. Decide it if we have a precommit quorum or a
        // stored commit certificate for it. The certificate is checked separately
        // because a synced commit certificate is not rebuilt from tallied votes.
        // L49
        if self.round_state.decision.is_none()
            && (self.vote_keeper.commit_certificate(proposal.round(), &proposal.value().id()).is_some()
                || self.vote_keeper.is_threshold_met(&proposal.round(), VoteType::Precommit, Threshold::Value(proposal.value().id())))
        {
            return Some(RoundInput::ProposalAndPrecommitValue(proposal));
        }

        // If the proposal is for a different round, return.
        // This check must be after the L49 check above because a commit quorum from any round
        // should result in a decision.
        if self.round_state.round != proposal.round() {
            return None;
        }

        // Determine if there is a polka for the current round from the vote keeper
        let polka_for_current = self.vote_keeper.is_threshold_met(&proposal.round(), VoteType::Prevote, Threshold::Value(proposal.value().id()));

        let polka_current = polka_for_current && step_ge(self.round_state.step, Step::Prevote);

        // L36
        if polka_current {
            return Some(RoundInput::ProposalAndPolkaCurrent(proposal));
        }

        // L28
        if self.round_state.step == Step::Propose && polka_previous {
            return Some(RoundInput::ProposalAndPolkaPrevious(proposal));
        }

        if proposal.pol_round().is_nil() {
            // L22
            return Some(RoundInput::Proposal(proposal));
        }

        // We have `vr >= 0` without a  matching polka from round `vr`,
        // so we do not do anything and wait either:
        // - For more votes to arrive and form a polka
        // - For the Propose timeout to expire, prevote nil and move to prevote
        None
    }

    // [port, T11]
    pub(crate) fn store_and_multiplex_proposal(&mut self, signed_proposal: SignedProposal<Ctx>, validity: Validity) -> (r: Option<RoundInput<Ctx>>)
        requires
            old(self).keepers_ok(), signed_proposal.message.height == old(self).round_state.height,
            one_proposer::<Ctx>(old(self).proposal_keeper.props(signed_proposal.message.round), signed_proposal),
        ensures
            *self == (Driver::<Ctx> { proposal_keeper: self.proposal_keeper, ..*old(self) }),
            proposal_kept::<Ctx>(old(self).proposal_keeper, self.proposal_keeper, signed_proposal, validity),
            r == mux_prop::<Ctx>(self.vote_keeper, self.round_state, signed_proposal.message, validity),
    {
        // Should only receive proposals for our height.
        assert(self.round_state.height == signed_proposal.message.height);

        let proposal = signed_proposal.message.clone();
        let ghost m = signed_proposal.message;

        // Store the proposal and its validity, recording evidence if it reveals an equivocation.
        if let StoreProposalResult::Equivocation { existing, conflicting } = self.proposal_keeper.store_proposal(signed_proposal, validity) {
            self.proposal_keeper.record_evidence(existing, conflicting);
        }
        proof {
            let pk0 = old(self).proposal_keeper;
            let pk1 = self.proposal_keeper;
            assert forall|q: Round| q != m.round implies #[trigger] pk1.props(q) == pk0.props(q) by {}
            assert forall|r: Round, i: int| 0 <= i < pk1.props(r).len() implies (#[trigger] pk1.props(r)[i]).0.message.height == self.round_state.height by {
                if r == m.round {
                    lemma_place::<Ctx>(pk0.props(r), m);
                    if i < pk0.props(r).len() { assert(pk0.props(r)[i].0.message.height == self.round_state.height); }
                } else {
                    assert(pk1.props(r) == pk0.props(r));
                }
            }
        }

        self.multiplex_proposal(proposal, validity)
    }

    /// Feed each precommit in the extended commit certificate to the vote keeper.
    ///
    /// A certificate carries a supermajority decision, so each certified vote replaces
    /// any potential conflicting precommit vote stored in the vote keeper, while also
    /// recording an equivocation evidence if a conflicting stored precommit is found.
    ///
    /// The threshold output is intentionally discarded: the caller produces its
    /// own `RoundInput` for the state machine, and the vote keeper's per-round
    /// `emitted_outputs` set deduplicates repeated outputs if the same threshold
    /// is reached again via network votes.
    // [port, T1, T2, T8]
    fn apply_commit_certificate_votes(&mut self, certificate: &ExtendedCommitCertificate<Ctx>)
        requires old(self).vote_keeper.wf(),
        ensures
            *self == (Driver::<Ctx> { vote_keeper: self.vote_keeper, ..*old(self) }),
            poured::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes()),
            poured_told::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes(), old(self).round_state.round),
            self.vote_keeper.commit_certificates == old(self).vote_keeper.commit_certificates,
            grown::<Ctx>(old(self).vote_keeper, self.vote_keeper, VoteType::Precommit, certificate.round, NilOrVal::Val(certificate.value_id), true),
    {
        let this_round = self.round_state.round;
        let ghost vk0 = self.vote_keeper;
        let ghost vs = certificate.spec_votes();
        let ghost r = certificate.round;
        let ghost id = NilOrVal::Val(certificate.value_id);
        let mut i: usize = 0;
        proof { lemma_grown_self::<Ctx>(vk0, VoteType::Precommit, r, id, true); }
        while i < certificate.commit_signatures.len()
            invariant
                0 <= i <= certificate.commit_signatures@.len(), vs == certificate.spec_votes(), r == certificate.round, id == NilOrVal::Val(certificate.value_id),
                vk0 == old(self).vote_keeper, this_round == self.round_state.round,
                *self == (Driver::<Ctx> { vote_keeper: self.vote_keeper, ..*old(self) }),
                poured::<Ctx>(vk0, self.vote_keeper, r, vs.take(i as int)), self.vote_keeper.commit_certificates == vk0.commit_certificates,
                poured_told::<Ctx>(vk0, self.vote_keeper, r, vs.take(i as int), this_round),
                grown::<Ctx>(vk0, self.vote_keeper, VoteType::Precommit, r, id, true),
            decreases certificate.commit_signatures@.len() - i,
        {
            let commit_signature = &certificate.commit_signatures[i];
            let vote = new_precommit(&self.ctx, certificate.height.clone(), certificate.round, NilOrVal::Val(certificate.value_id.clone()), commit_signature.address.clone());
            let vote = if let Some(extension) = commit_signature.extension.clone() { vote.extend(extension) } else { vote };
            let signed_vote = SignedMessage::new(vote, commit_signature.signature.clone());
            let ghost k = self.vote_keeper;
            assert(signed_vote == vs[i as int]);
            let out = self.vote_keeper.apply_vote_from_certificate(signed_vote, this_round);
            proof {
                lemma_vote_grown::<Ctx>(k, self.vote_keeper, signed_vote, this_round, true, out);
                lemma_grown_trans::<Ctx>(vk0, k, self.vote_keeper, VoteType::Precommit, r, id);
                lemma_poured_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
                lemma_told_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
            }
            i += 1;
        }
        assert(vs.take(i as int) =~= vs);
    }

    /// Feed each prevote in the polka certificate to the vote keeper.
    ///
    /// A certificate carries a supermajority validation, so each certified vote replaces
    /// any potential conflicting prevote stored in the vote keeper, while also recording
    /// an equivocation evidence if a conflicting stored prevote is found.
    ///
    /// The threshold output is intentionally discarded: the caller produces its
    /// own `RoundInput` for the state machine, and the vote keeper's per-round
    /// `emitted_outputs` set deduplicates repeated outputs if the same threshold
    /// is reached again via network votes.
    // [port, T1, T8]
    fn apply_polka_certificate_votes(&mut self, certificate: &PolkaCertificate<Ctx>)
        requires old(self).vote_keeper.wf(),
        ensures
            *self == (Driver::<Ctx> { vote_keeper: self.vote_keeper, ..*old(self) }),
            poured::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes()),
            poured_told::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes(), old(self).round_state.round),
            self.vote_keeper.commit_certificates == old(self).vote_keeper.commit_certificates,
            grown::<Ctx>(old(self).vote_keeper, self.vote_keeper, VoteType::Prevote, certificate.round, NilOrVal::Val(certificate.value_id), true),
    {
        let this_round = self.round_state.round;
        let ghost vk0 = self.vote_keeper;
        let ghost vs = certificate.spec_votes();
        let ghost r = certificate.round;
        let ghost id = NilOrVal::Val(certificate.value_id);
        let votes = certificate.votes(&self.ctx);
        let mut i: usize = 0;
        proof { lemma_grown_self::<Ctx>(vk0, VoteType::Prevote, r, id, true); }
        while i < votes.len()
            invariant
                0 <= i <= votes@.len(), vs == certificate.spec_votes(), votes@ == vs, r == certificate.round, id == NilOrVal::Val(certificate.value_id),
                vk0 == old(self).vote_keeper, this_round == self.round_state.round,
                *self == (Driver::<Ctx> { vote_keeper: self.vote_keeper, ..*old(self) }),
                poured::<Ctx>(vk0, self.vote_keeper, r, vs.take(i as int)), self.vote_keeper.commit_certificates == vk0.commit_certificates,
                poured_told::<Ctx>(vk0, self.vote_keeper, r, vs.take(i as int), this_round),
                grown::<Ctx>(vk0, self.vote_keeper, VoteType::Prevote, r, id, true),
            decreases votes@.len() - i,
        {
            let signed_vote = votes[i].clone();
            let ghost k = self.vote_keeper;
            let out = self.vote_keeper.apply_vote_from_certificate(signed_vote, this_round);
            proof {
                lemma_vote_grown::<Ctx>(k, self.vote_keeper, signed_vote, this_round, true, out);
                lemma_grown_trans::<Ctx>(vk0, k, self.vote_keeper, VoteType::Prevote, r, id);
                lemma_poured_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
                lemma_told_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
            }
            i += 1;
        }
        assert(vs.take(i as int) =~= vs);
    }

    // [port, T1, T11]
    pub(crate) fn store_and_multiplex_commit_certificate(&mut self, certificate: ExtendedCommitCertificate<Ctx>) -> (r: RoundInput<Ctx>)
        requires old(self).keepers_ok(), certificate.height == old(self).round_state.height,
        ensures
            *self == (Driver::<Ctx> { vote_keeper: self.vote_keeper, ..*old(self) }),
            poured::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes()),
            poured_told::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes(), old(self).round_state.round),
            forall|q: Round| #[trigger] self.vote_keeper.commit_certificates.spec_get(q) ==
                (if q == certificate.round { Some(certificate) } else { old(self).vote_keeper.commit_certificates.spec_get(q) }),
            grown::<Ctx>(old(self).vote_keeper, self.vote_keeper, VoteType::Precommit, certificate.round, NilOrVal::Val(certificate.value_id), true),
            r == mux_commit::<Ctx>(self.proposal_keeper, self.round_state, certificate.round, certificate.value_id),
    {
        // Should only receive proposals for our height.
        assert(self.round_state.height == certificate.height);

        let certificate_round = certificate.round;
        let certificate_value_id = certificate.value_id.clone();

        self.apply_commit_certificate_votes(&certificate);

        // Store the certificate
        let ghost k = self.vote_keeper;
        self.vote_keeper.store_commit_certificate(certificate);
        proof {
            let vk0 = old(self).vote_keeper;
            let k1 = self.vote_keeper;
            assert(k1.per_round == k.per_round);
            assert forall|q: Round| #[trigger] k1.kv(q) == k.kv(q) by {}
            assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] k1.said(q, o) == k.said(q, o) by {}
            assert forall|q: Round| #[trigger] k1.polka(q) == k.polka(q) by {}
            lemma_grown_store::<Ctx>(vk0, k, k1, VoteType::Precommit, certificate_round, NilOrVal::Val(certificate_value_id));
        }

        // Check for associated Proposal: if found and valid, decide it
        if let Some((signed_proposal, validity)) = self.proposal_and_validity_for_round_and_value(certificate_round, certificate_value_id) {
            if validity.is_valid() {
                return RoundInput::ProposalAndPrecommitValue(signed_proposal.message.clone());
            }
        }

        // Proposal not received or deemed invalid
        if self.round().lt(&certificate_round) {
            RoundInput::SkipRound(certificate_round)
        } else {
            RoundInput::PrecommitAny
        }
    }

    /// Store the polka certificate and multiplex the proposal.
    /// Returns the round and the input to the round state machine, based on our proposal in the
    /// current round for the certificate's value:
    /// - its pol_round is the certificate's round: `ProposalAndPolkaPrevious` if it is valid,
    ///   `InvalidProposalAndPolkaPrevious` if not, at the proposal's round (L28, L32)
    /// - it is valid and at the certificate's round: `ProposalAndPolkaCurrent` (L36)
    /// - it is invalid and at the certificate's round, or there is no such proposal:
    ///   `PolkaAny` (L34)
    ///
    /// A certificate from a future round gives `SkipRound`. Any other case gives `None`.
    // [port, T1, T8, T11]
    pub(crate) fn store_and_multiplex_polka_certificate(&mut self, certificate: PolkaCertificate<Ctx>) -> (r: Option<(Round, RoundInput<Ctx>)>)
        requires old(self).keepers_ok(), certificate.height == old(self).round_state.height,
        ensures
            *self == (Driver::<Ctx> { vote_keeper: self.vote_keeper, ..*old(self) }),
            poured::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes()),
            poured_told::<Ctx>(old(self).vote_keeper, self.vote_keeper, certificate.round, certificate.spec_votes(), old(self).round_state.round),
            self.vote_keeper.commit_certificates == old(self).vote_keeper.commit_certificates,
            grown::<Ctx>(old(self).vote_keeper, self.vote_keeper, VoteType::Prevote, certificate.round, NilOrVal::Val(certificate.value_id), true),
            r == mux_polka::<Ctx>(self.proposal_keeper, self.round_state, certificate.round, certificate.value_id),
    {
        // Should only receive proposals for our height.
        assert(self.round_state.height == certificate.height);

        let certificate_round = certificate.round;
        let certificate_value_id = certificate.value_id.clone();

        // Applying the certificate's votes records the polka in the vote keeper,
        // which builds and stores the polka certificate.
        self.apply_polka_certificate_votes(&certificate);

        // Future-round polka certificates trigger SkipRound; the proposal-matching
        // paths below only apply to the current or a past round.
        if self.round().lt(&certificate_round) {
            return Some((certificate_round, RoundInput::SkipRound(certificate_round)));
        }

        proof { lemma_place_id::<Ctx>(self.proposal_keeper.props(self.round_state.round), certificate_value_id); }
        let (signed_proposal, validity) = match self.proposal_and_validity_for_round_and_value(self.round(), certificate_value_id.clone()) {
            Some(x) => (&x.0, x.1),
            None => { return Some((certificate_round, RoundInput::PolkaAny)); },
        };

        let proposal = &signed_proposal.message;

        if certificate_value_id.eq(&proposal.value().id()) {
            if validity.is_valid() {
                if proposal.pol_round() == certificate_round {
                    Some((proposal.round(), RoundInput::ProposalAndPolkaPrevious(proposal.clone())))
                } else if proposal.round() == certificate_round {
                    Some((proposal.round(), RoundInput::ProposalAndPolkaCurrent(proposal.clone())))
                } else {
                    None
                }
            } else if proposal.pol_round() == certificate_round {
                Some((proposal.round(), RoundInput::InvalidProposalAndPolkaPrevious(proposal.clone())))
            } else if proposal.round() == certificate_round {
                // L34
                Some((certificate_round, RoundInput::PolkaAny))
            } else {
                None
            }
        } else {
            Some((certificate_round, RoundInput::PolkaAny))
        }
    }

    /// After a vote threshold change for a given round, check if we have a polka for nil, some value or any,
    /// based on the type of threshold and the current proposal.
    // [port, T1, T8]
    pub(crate) fn multiplex_vote_threshold(&self, new_threshold: VKOutput<ValueId<Ctx>>, threshold_round: Round) -> (r: (Round, RoundInput<Ctx>))
        requires self.keepers_ok(),
        ensures r == mux_threshold::<Ctx>(self.proposal_keeper, self.round_state, new_threshold, threshold_round),
    {
        match new_threshold {
            VKOutput::PolkaAny => (threshold_round, RoundInput::PolkaAny),
            VKOutput::PolkaNil => (threshold_round, RoundInput::PolkaNil),
            VKOutput::PrecommitAny => (threshold_round, RoundInput::PrecommitAny),
            VKOutput::SkipRound(r) => (threshold_round, RoundInput::SkipRound(r)),
            VKOutput::PrecommitValue(v) => {
                if let Some(proposal) = self.valid_proposal_for_round_and_value(threshold_round, v) {
                    (threshold_round, RoundInput::ProposalAndPrecommitValue(proposal.message.clone()))
                } else if self.round().lt(&threshold_round) {
                    (threshold_round, RoundInput::SkipRound(threshold_round))
                } else {
                    (threshold_round, RoundInput::PrecommitAny)
                }
            }
            VKOutput::PolkaValue(v) => {
                if let Some((proposal, validity)) = self.proposal_and_validity_for_round_and_value(self.round(), v) {
                    let proposal = &proposal.message;
                    // We have a proposal for the same value as the threshold.
                    // validity proposal(v, roundp, pol_round)  threshold(v, threshold_round)   Output Line
                    // ====================================================================================
                    // invalid  (v, roundp, pol_round)          (v, pol_round)                  InvalidProposalAndPolkaPrevious L32
                    // valid    (v, roundp, pol_round)          (v, pol_round)                  ProposalAndPolkaPrevious L30
                    //
                    // valid    (v, roundp, pol_round)          (v, roundp)                     ProposalAndPolkaCurrent L36
                    // valid    (v, roundp, nil)                (v, roundp)                     ProposalAndPolkaCurrent L36
                    //
                    // *         *                              (v, threshold_round)            PolkaAny L34
                    let proposal_round = proposal.round();
                    let pol_round = proposal.pol_round();
                    let pol_round_match = pol_round == threshold_round;
                    let round_match = proposal_round == threshold_round;

                    match pol_round {
                        // L32 - state machine will vote nil
                        Round::Some(_) if !validity.is_valid() && pol_round_match => (
                            proposal_round,
                            RoundInput::InvalidProposalAndPolkaPrevious(proposal.clone()),
                        ),
                        // L30
                        Round::Some(_) if validity.is_valid() && pol_round_match => (
                            proposal_round,
                            RoundInput::ProposalAndPolkaPrevious(proposal.clone()),
                        ),
                        // L36 with pol_round != *
                        _ if round_match && validity.is_valid() => (
                            threshold_round,
                            RoundInput::ProposalAndPolkaCurrent(proposal.clone()),
                        ),
                        _ => (threshold_round, RoundInput::PolkaAny),
                    }
                } else {
                    // L34
                    (threshold_round, RoundInput::PolkaAny)
                }
            }
        }
    }

    /// After a step change, check for inputs to be sent to the round state machine.
    // [port, T1, T8, T9]
    pub(crate) fn multiplex_step_change(&self, round: Round) -> (r: Vec<(Round, RoundInput<Ctx>)>)
        requires self.keepers_ok(),
        ensures r@ == mux_step::<Ctx>(self.vote_keeper, self.proposal_keeper, self.round_state, round),
    {
        let mut result: Vec<(Round, RoundInput<Ctx>)> = Vec::new();
        let ghost vk = self.vote_keeper;
        let ghost pk = self.proposal_keeper;
        let ghost rs = self.round_state;

        let proposals = self.proposals_and_validities_for_round(round);
        let ghost ps = proposals@;

        let mut i: usize = 0;
        while i < proposals.len()
            invariant
                0 <= i <= proposals@.len(), proposals@ == ps, ps == pk.props(round), self.keepers_ok(),
                vk == self.vote_keeper, pk == self.proposal_keeper, rs == self.round_state,
                result@ == mux_all::<Ctx>(vk, pk, rs, round, ps.take(i as int)),
            decreases proposals@.len() - i,
        {
            let (signed_proposal, validity) = &proposals[i];
            let proposal = &signed_proposal.message;
            let step = self.round_state().step;
            proof {
                assert(ps.take(i + 1).drop_last() =~= ps.take(i as int));
                assert(ps.take(i + 1).last() == ps[i as int]);
                assert(pk.props(round)[i as int].0.message.height == rs.height);
            }

            match step {
                Step::Propose => {
                    if let Some(input) = self.multiplex_proposal(proposal.clone(), *validity) {
                        result.push((self.round(), input))
                    }
                }

                Step::Prevote if has_polka_value(&self.vote_keeper, round, proposal) => result
                    .push(self.multiplex_vote_threshold(VKOutput::PolkaValue(proposal.value().id()), round)),

                _ => {}
            }
            i += 1;
        }
        assert(ps.take(i as int) =~= ps);

        let thresholds = find_non_value_threshold(&self.vote_keeper, round);
        let ghost a = mux_all::<Ctx>(vk, pk, rs, round, ps);
        let ghost b = non_value::<Ctx>(vk, round);
        let ghost f = |th: VKOutput<ValueId<Ctx>>| mux_threshold::<Ctx>(pk, rs, th, round);
        assert(b.take(0).map_values(f) =~= Seq::empty());
        assert(a + b.take(0).map_values(f) =~= a);
        let mut j: usize = 0;
        while j < thresholds.len()
            invariant
                0 <= j <= thresholds@.len(), thresholds@ == b, self.keepers_ok(),
                pk == self.proposal_keeper, rs == self.round_state,
                f == (|th: VKOutput<ValueId<Ctx>>| mux_threshold::<Ctx>(pk, rs, th, round)),
                result@ == a + b.take(j as int).map_values(f),
            decreases thresholds@.len() - j,
        {
            result.push(self.multiplex_vote_threshold(thresholds[j].clone(), round));
            j += 1;
            assert(result@ =~= a + b.take(j as int).map_values(f));
        }
        assert(b.take(j as int) =~= b);

        result
    }
}

proof fn lemma_poured_step<Ctx: Context>(vk0: VoteKeeper<Ctx>, k: VoteKeeper<Ctx>, k1: VoteKeeper<Ctx>, r: Round, vs: Seq<SignedVote<Ctx>>, i: int, now: Round, out: Option<VKOutput<ValueId<Ctx>>>)
    requires
        0 <= i < vs.len(), poured::<Ctx>(vk0, k, r, vs.take(i)), vs[i].message.round == r, vote_applied::<Ctx>(k, k1, vs[i], now, true, out),
    ensures poured::<Ctx>(vk0, k1, r, vs.take(i + 1)),
{
    let v = vs[i];
    let t1 = vs.take(i + 1);
    assert(t1.drop_last() =~= vs.take(i));
    assert(t1.last() == v);
    assert(k.kv(r) == pour::<Ctx>(vk0.vals(), vk0.kv(r), vs.take(i)));
    assert forall|q: Round| #[trigger] k1.kv(q) == (if q == r { pour::<Ctx>(vk0.vals(), vk0.kv(r), t1) } else { vk0.kv(q) }) by {
        if q != r { assert(k1.kv(q) == k.kv(q)); }
    }
    assert forall|a: Ctx::Address| #[trigger] k1.evidence.pairs(a) == pour_pairs::<Ctx>(vk0.vals(), vk0.kv(r), vk0.evidence.pairs(a), t1, a) by {
        assert(k.evidence.pairs(a) == pour_pairs::<Ctx>(vk0.vals(), vk0.kv(r), vk0.evidence.pairs(a), vs.take(i), a));
        if a != v.message.validator_address { assert(k1.evidence.pairs(a) == k.evidence.pairs(a)); }
    }
    assert forall|q: Round| q != r implies #[trigger] k1.polka(q) == vk0.polka(q) by { assert(k.polka(q) == vk0.polka(q)); }
}

/// And what was told.
proof fn lemma_told_step<Ctx: Context>(vk0: VoteKeeper<Ctx>, k: VoteKeeper<Ctx>, k1: VoteKeeper<Ctx>, r: Round, vs: Seq<SignedVote<Ctx>>, i: int, now: Round, out: Option<VKOutput<ValueId<Ctx>>>)
    requires
        0 <= i < vs.len(), poured::<Ctx>(vk0, k, r, vs.take(i)), poured_told::<Ctx>(vk0, k, r, vs.take(i), now), vs[i].message.round == r,
        vote_applied::<Ctx>(k, k1, vs[i], now, true, out),
    ensures poured_told::<Ctx>(vk0, k1, r, vs.take(i + 1), now),
{
    let t1 = vs.take(i + 1);
    assert(t1.drop_last() =~= vs.take(i));
    assert(t1.last() == vs[i]);
    let vals = vk0.vals();
    let kv = vk0.kv(r);
    assert(k.vals() == vals && k.kv(r) == pour::<Ctx>(vals, kv, vs.take(i)));
    assert(k1.kv(r) == pour::<Ctx>(vals, kv, t1));
    assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] k1.said(q, o) == (vk0.said(q, o) || (q == r && pour_said::<Ctx>(vals, kv, t1, now, o))) by {
        assert(k.said(q, o) == (vk0.said(q, o) || (q == r && pour_said::<Ctx>(vals, kv, vs.take(i), now, o))));
        if q != r { assert(k1.said(q, o) == k.said(q, o)); }
    }
}

/// Storing a certificate does not touch the votes.
proof fn lemma_grown_store<Ctx: Context>(vk0: VoteKeeper<Ctx>, k: VoteKeeper<Ctx>, k1: VoteKeeper<Ctx>, j: VoteType, r: Round, id: NilOrVal<ValueId<Ctx>>)
    requires grown::<Ctx>(vk0, k, j, r, id, true), k1.per_round == k.per_round, k1.validator_set == k.validator_set,
    ensures grown::<Ctx>(vk0, k1, j, r, id, true),
{
    assert forall|q: Round| #[trigger] k1.kv(q) == k.kv(q) by {}
    assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] k1.said(q, o) == k.said(q, o) by {}
    assert(k1.vals() == k.vals());
    assert forall|x: VoteType, y: NilOrVal<ValueId<Ctx>>| #[trigger] reached::<Ctx>(k1, r, x, y) == reached::<Ctx>(k, r, x, y) by { assert(k1.kv(r) == k.kv(r)); }
    assert forall|x: VoteType| #[trigger] reached_any::<Ctx>(k1, r, x) == reached_any::<Ctx>(k, r, x) by { assert(k1.kv(r) == k.kv(r)); }
    assert forall|o: VKOutput<ValueId<Ctx>>| #[trigger] k1.said(r, o) implies vk0.said(r, o) || (holds::<Ctx>(k1, r, o) && about::<Ctx>(j, id, o)) by {
        assert(k.said(r, o));
    }
}

/// [port, T9] upstream's derived `>=` on `Step`
pub fn step_ge(a: Step, b: Step) -> (r: bool)
    ensures r == (rank(a) >= rank(b)),
{ step_rank(a) >= step_rank(b) }

// [port, T9]
fn step_rank(s: Step) -> (r: u8)
    ensures r == rank(s),
{ match s { Step::Unstarted => 0, Step::Propose => 1, Step::Prevote => 2, Step::Precommit => 3, Step::Commit => 4 } }

// [port, T8, T9]
fn find_non_value_threshold<Ctx: Context>(votekeeper: &VoteKeeper<Ctx>, round: Round) -> (outputs: Vec<VKOutput<ValueId<Ctx>>>)
    requires votekeeper.wf(),
    ensures outputs@ == non_value::<Ctx>(*votekeeper, round),
{
    let mut outputs: Vec<VKOutput<ValueId<Ctx>>> = Vec::new();
    if has_polka_nil(votekeeper, round) {
        outputs.push(VKOutput::PolkaNil);
        assert(outputs@ =~= seq![VKOutput::<ValueId<Ctx>>::PolkaNil]);
    } else if has_polka_any(votekeeper, round) {
        outputs.push(VKOutput::PolkaAny);
        assert(outputs@ =~= seq![VKOutput::<ValueId<Ctx>>::PolkaAny]);
    }
    assert(!reached::<Ctx>(*votekeeper, round, VoteType::Prevote, NilOrVal::Nil) && !reached_any::<Ctx>(*votekeeper, round, VoteType::Prevote) ==> outputs@ =~= Seq::empty());
    if has_precommit_any(votekeeper, round) {
        outputs.push(VKOutput::PrecommitAny)
    }
    outputs
}

/// Check if we have a polka for a value
fn has_polka_value<Ctx: Context>(votekeeper: &VoteKeeper<Ctx>, round: Round, proposal: &Proposal<Ctx>) -> (b: bool)
    requires votekeeper.wf(),
    ensures b == reached::<Ctx>(*votekeeper, round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(*proposal))),
{ votekeeper.is_threshold_met(&round, VoteType::Prevote, Threshold::Value(proposal.value().id())) }

/// Check if we have a polka for nil
fn has_polka_nil<Ctx: Context>(votekeeper: &VoteKeeper<Ctx>, round: Round) -> (b: bool)
    requires votekeeper.wf(),
    ensures b == reached::<Ctx>(*votekeeper, round, VoteType::Prevote, NilOrVal::Nil),
{ votekeeper.is_threshold_met(&round, VoteType::Prevote, Threshold::Nil) }

/// Check if we have a polka for any
fn has_polka_any<Ctx: Context>(votekeeper: &VoteKeeper<Ctx>, round: Round) -> (b: bool)
    requires votekeeper.wf(),
    ensures b == reached_any::<Ctx>(*votekeeper, round, VoteType::Prevote),
{ votekeeper.is_threshold_met(&round, VoteType::Prevote, Threshold::Any) }

/// Check if we have a quorum of precommits for any
fn has_precommit_any<Ctx: Context>(votekeeper: &VoteKeeper<Ctx>, round: Round) -> (b: bool)
    requires votekeeper.wf(),
    ensures b == reached_any::<Ctx>(*votekeeper, round, VoteType::Precommit),
{ votekeeper.is_threshold_met(&round, VoteType::Precommit, Threshold::Any) }

} // verus!
