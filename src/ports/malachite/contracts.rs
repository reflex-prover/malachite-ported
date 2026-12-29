//! Independent callers check public postconditions and selected preconditions.
//! stated.py checks call coverage. clauses.py reports postcondition deletions
//! these callers do not detect. The As and Is adapters check the host traits
//! in both directions, and a concrete host demonstrates instantiation.
use vstd::prelude::*;
use super::reference::*;
use super::types::*;
use super::view::*;
use super::votekeeper::tally::*;
use super::votekeeper::evidence::EvidenceMap as VoteEvidenceMap;
use super::votekeeper::keeper::{Output as VKOutput, PerRound, RecordVoteError, VoteKeeper, vote_applied, votes_for, in_pairs, two_thirds};
use super::votekeeper::count::{VoteCount, count_ok};
use super::votekeeper::value_weights::ValuesWeights;
use super::votekeeper::round_votes::{RoundVotes, votes_ok};
use super::votekeeper::round_weights::RoundWeights;
use super::map::{VecMap, VecSet};
use super::state_machine::state::{State as RoundState, *};
use super::state_machine::state_machine::*;
use super::state_machine::transition::Transition;
use super::state_machine::input::Input as RoundInput;
use super::state_machine::output::Output as RoundOutput;
use super::driver::input::Input;
use super::driver::output::*;
use super::driver::error::Error;
use super::driver::proposal_keeper::{EvidenceMap as ProposalEvidenceMap, PerRound as RoundProposals, ProposalKeeper, StoreProposalResult, stored, stored_result, evidence_added};
use super::driver::model::*;
use super::driver::claims::*;
use super::driver::feed::lemma_polka_kept;
use super::driver::glue::lemma_filtered;
use super::driver::driver::{Driver, begun};
use super::machine::*;
use super::shown::*;
use super::exec_bridge::*;
use super::published::{maps_fixed, places_fixed, no_timer_fixed};
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Clock, Out, power, total, quorum};
use crate::protocol::Tendermint::node::{Label, Me, init_node};
use crate::protocol::Tendermint::dist::*;

verus! {

// ---------------------------------------------------------------
// Thresholds
// ---------------------------------------------------------------

/// Exact for every weight, every total and every fraction: nothing is rounded and nothing overflows.
pub fn threshold_met(p: &ThresholdParam, weight: u64, all: u64) -> (b: bool)
    ensures b == (weight as int * p.denominator as int > all as int * p.numerator as int),
{
    p.is_met(weight, all)
}

/// The thresholds consensus runs with: more than two thirds, and more than one third.
pub fn default_thresholds(weight: u64, all: u64) -> (r: (ThresholdParams, bool, bool))
    ensures standard(r.0), r.1 == (3 * weight > 2 * all), r.2 == (3 * weight > all),
{
    let p = ThresholdParams::default();
    (p, p.quorum.is_met(weight, all), p.honest.is_met(weight, all))
}

/// The least weight that meets the threshold, when one fits.
pub fn least_weight(p: &ThresholdParam, all: u64) -> (r: u64)
    requires p.denominator > 0,
    ensures
        r < u64::MAX || p.numerator < p.denominator ==> r * p.denominator > all * p.numerator && (r - 1) * p.denominator <= all * p.numerator,
        r == u64::MAX ==> forall|w: int| 0 <= w < u64::MAX ==> #[trigger] (w * p.denominator) <= all * p.numerator,
{
    let r = p.min_expected(all);
    proof {
        assert forall|w: int| r == u64::MAX && 0 <= w < u64::MAX implies #[trigger] (w * p.denominator) <= all * p.numerator by { assert(!met(*p, w, all as int)); }
    }
    r
}

// ---------------------------------------------------------------
// The machine: a height's beginning, and its calls
// ---------------------------------------------------------------

/// Consensus begins at its first height.
pub fn machine_new<Ctx: Context>(ctx: Ctx, height: Ctx::Height, vs: Ctx::ValidatorSet, address: Ctx::Address, params: ThresholdParams, Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>) -> (r: Machine<Ctx>)
    requires params.quorum.numerator == 2, params.quorum.denominator == 3, params.honest.numerator == 1, params.honest.denominator == 3,
    ensures
        r.ok(), r.run@.calls.len() == 0, r.given@@.len() == 0, r.gave@@.len() == 0, begun::<Ctx>(r.driver, height, vs, address, proposer),
        r.driver.me() == (Me::<Sh<Ctx>> { addr: address, height, vals: powers(vs.vals()), proposer }),
{
    Machine::new(ctx, height, vs, address, params, Ghost(proposer))
}

/// Another height begins. Nothing of the last one stays, but the address and the thresholds.
pub fn machine_next_height<Ctx: Context>(m: &mut Machine<Ctx>, height: Ctx::Height, vs: Ctx::ValidatorSet, Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>)
    requires old(m).ok(),
    ensures
        m.ok(), m.run@.calls.len() == 0, m.given@@.len() == 0, m.gave@@.len() == 0, begun::<Ctx>(m.driver, height, vs, old(m).driver.address, proposer),
        m.driver.me() == (Me::<Sh<Ctx>> { addr: old(m).driver.me().addr, height, vals: powers(vs.vals()), proposer }),
{
    proof {
        let r = old(m).run@;
        if r.calls.len() > 0 { assert(did::<Ctx>(r.at[r.calls.len() - 1], r.calls[r.calls.len() - 1], r.at[r.calls.len() as int])); }
    }
    m.move_to_height(height, vs, Ghost(proposer))
}

/// One input: what the driver claims of it, and what the records gain. The input is recorded whatever comes of it, the
/// outputs are those returned, in their order.
pub fn machine_process<Ctx: Context>(m: &mut Machine<Ctx>, msg: Input<Ctx>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
    requires old(m).ok(), host_ok::<Ctx>(old(m).driver, msg),
    ensures
        m.ok(), m.run@.calls == old(m).run@.calls.push(Call::Process(msg, r)), m.run@.at == old(m).run@.at.push(m.driver),
        old(m).driver.wf(), m.driver.wf(), processed::<Ctx>(old(m).driver, msg, m.driver, r),
        m.given@@ == old(m).given@@.push(msg),
        m.gave@@ == old(m).gave@@ + (match r { Ok(v) => v@, Err(_) => Seq::empty() }),
{
    let ghost g = msg;
    let r = m.process(msg);
    proof { assert(old(m).given@@ + seq![g] =~= old(m).given@@.push(g)); }
    r
}

/// The four calls about evidence. Nothing is given or handed out, and nothing but the evidence changes: not the round state,
/// not the log, not a stored vote or proposal.
pub open spec fn only_evidence<Ctx: Context>(a: Machine<Ctx>, k: Call<Ctx>, b: Machine<Ctx>) -> bool {
    &&& b.ok() && b.given@@ == a.given@@ && b.gave@@ == a.gave@@
    &&& b.run@.calls == a.run@.calls.push(k) && b.run@.at == a.run@.at.push(b.driver)
    &&& b.driver.round_state == a.driver.round_state && b.driver.log@ == a.driver.log@
    &&& b.driver.vote_keeper.per_round == a.driver.vote_keeper.per_round && b.driver.vote_keeper.commit_certificates == a.driver.vote_keeper.commit_certificates
    &&& b.driver.proposal_keeper.per_round == a.driver.proposal_keeper.per_round
}

pub fn machine_compares<Ctx: Context>(m: &mut Machine<Ctx>, vote: SignedVote<Ctx>) -> (r: Option<DoubleVote<Ctx>>)
    requires old(m).ok(),
    ensures only_evidence::<Ctx>(*old(m), Call::CompareVote(vote, r), *m), vote_compared::<Ctx>(old(m).driver, vote, m.driver, r),
{
    hide(Machine::ok);
    m.detect_vote_equivocation(vote)
}

pub fn machine_records<Ctx: Context>(m: &mut Machine<Ctx>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>) -> (r: bool)
    requires old(m).ok(),
    ensures only_evidence::<Ctx>(*old(m), Call::RecordProposals(x, y, r), *m), proposals_recorded::<Ctx>(old(m).driver, x, y, m.driver, r),
{
    m.record_proposal_evidence(x, y)
}

pub fn machine_takes_votes<Ctx: Context>(m: &mut Machine<Ctx>) -> (r: VoteEvidenceMap<Ctx>)
    requires old(m).ok(),
    ensures only_evidence::<Ctx>(*old(m), Call::TakeVoteEvidence(r), *m), vote_evidence_taken::<Ctx>(old(m).driver, m.driver, r), r.wf(),
{
    hide(Machine::ok);
    m.take_vote_evidence()
}

pub fn machine_takes_proposals<Ctx: Context>(m: &mut Machine<Ctx>) -> (r: ProposalEvidenceMap<Ctx>)
    requires old(m).ok(),
    ensures only_evidence::<Ctx>(*old(m), Call::TakeProposalEvidence(r), *m), proposal_evidence_taken::<Ctx>(old(m).driver, m.driver, r), r.wf(),
{
    m.take_proposal_evidence()
}

// ---------------------------------------------------------------
// The driver itself
// ---------------------------------------------------------------

pub fn driver_new<Ctx: Context>(ctx: Ctx, height: Ctx::Height, vs: Ctx::ValidatorSet, address: Ctx::Address, params: ThresholdParams, Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>) -> (r: Driver<Ctx>)
    requires params.quorum.numerator == 2, params.quorum.denominator == 3, params.honest.numerator == 1, params.honest.denominator == 3,
    ensures begun::<Ctx>(r, height, vs, address, proposer), r.ctx == ctx, r.threshold_params == params,
{
    Driver::new(ctx, height, vs, address, params, Ghost(proposer))
}

pub fn driver_next_height<Ctx: Context>(d: &mut Driver<Ctx>, height: Ctx::Height, vs: Ctx::ValidatorSet, Ghost(proposer): Ghost<spec_fn(int) -> Ctx::Address>)
    requires old(d).wf(),
    ensures begun::<Ctx>(*d, height, vs, old(d).address, proposer), d.ctx == old(d).ctx, d.threshold_params == old(d).threshold_params,
{
    d.move_to_height(height, vs, Ghost(proposer))
}

/// An input is refused, and then nothing changes, or it is taken in. Then the driver follows the rule its host asks for, if
/// any, and after it every rule that applies, each a step of Algorithm 1; it stores what came; and it returns what those
/// rules hand out, all of it, in order. It fails then only for want of a proposer, before it follows any rule.
pub fn driver_process<Ctx: Context>(d: &mut Driver<Ctx>, m: Input<Ctx>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
    requires old(d).wf(), host_ok::<Ctx>(*old(d), m),
    ensures
        d.wf(),
        refusal::<Ctx>(*old(d), m) matches Some(e) ==> r == Err::<Vec<Output<Ctx>>, Error<Ctx>>(e) && *d == *old(d),
        refusal::<Ctx>(*old(d), m) is None ==> {
            &&& position::<Ctx>(d.round_state) == target::<Ctx>(*old(d), m, *d)
            &&& kept::<Ctx>(*old(d), m, *d) && stays::<Ctx>(*old(d), *d)
            &&& d.proposer == (match m { Input::NewRound(_, _, p) => Some(p), _ => old(d).proposer })
            &&& d.orderly@ == (old(d).orderly@ && in_order::<Ctx>(*old(d), m))
            &&& d.heard() == old(d).heard() + messages::<Ctx>(m)
            &&& exists|more: Seq<Label<Sh<Ctx>>>| {
                    &&& #[trigger] new_rules::<Ctx>(*old(d), m, *d, more)
                    &&& d.followed() == old(d).followed() + received::<Ctx>(m) + asked_for::<Ctx>(*old(d), m) + more
                    &&& forall|i: int| 0 <= i < more.len() ==> by_evidence::<Sh<Ctx>>(#[trigger] more[i])
                }
            &&& r matches Ok(v) ==> d.handed() == old(d).handed() + lower_all::<Ctx>(v@)
            &&& r matches Err(e) ==> e == no_proposer::<Ctx>(*d)
            // it fails exactly if the input is something for the state machine and the round has no proposer; then, and whenever the round
            // has none, no rule is followed, and a round that was named is kept
            &&& r is Err == (!d.live() && amounts_to::<Ctx>(*old(d), m) is Some)
            &&& !d.live() ==> {
                    &&& d.followed() == old(d).followed() + received::<Ctx>(m) && d.handed() == old(d).handed()
                    &&& d.round_state == (match m { Input::NewRound(_, q, _) => RoundState::<Ctx> { round: q, ..old(d).round_state }, _ => old(d).round_state })
                }
            // the certificate it shows for its round, and what may not wait for another call
            &&& stamped::<Ctx>(*old(d), m, *d) && prompt::<Ctx>(*old(d), m, *d)
            // a polka certificate leaves the polka, and a certificate to show for it
            &&& m matches Input::PolkaCertificate(x) ==> {
                    &&& reached::<Ctx>(d.vote_keeper, x.round, VoteType::Prevote, NilOrVal::Val(x.value_id))
                    &&& d.vote_keeper.polka(x.round) matches Some(c) && (old(d).vote_keeper.polka(x.round) is None ==> c.value_id == x.value_id)
                }
        },
{
    let r = d.process(m);
    proof {
        if m is PolkaCertificate && refusal::<Ctx>(*old(d), m) is None { lemma_polka_kept::<Ctx>(old(d).vote_keeper, d.vote_keeper, m->PolkaCertificate_0); }
        if refusal::<Ctx>(*old(d), m) is None {
            let more = choose|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(*old(d), m, *d, more);
            assert(new_rules::<Ctx>(*old(d), m, *d, more));
        }
    }
    r
}

/// While the round's proposer is a validator, an input that is not refused never fails.
pub fn driver_process_live<Ctx: Context>(d: &mut Driver<Ctx>, m: Input<Ctx>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
    requires
        old(d).wf(), host_ok::<Ctx>(*old(d), m), refusal::<Ctx>(*old(d), m) is None,
        match m { Input::NewRound(_, _, p) => member(old(d).me().vals, p), _ => old(d).live() },
    ensures d.wf(), r is Ok, d.live(),
{
    let r = d.process(m);
    r
}

/// What the driver lets its host read.
pub fn driver_reads<Ctx: Context>(d: &Driver<Ctx>) -> (r: ((Ctx::Height, Round, Step), (bool, bool, bool, bool), Option<(Round, Ctx::Value)>))
    ensures
        r.0 == (d.round_state.height, d.round_state.round, d.round_state.step),
        r.1.0 == (d.round_state.step == Step::Propose), r.1.1 == (d.round_state.step == Step::Prevote), r.1.2 == (d.round_state.step == Step::Precommit), r.1.3 == (d.round_state.step == Step::Commit),
        match r.2 { Some((q, v)) => d.round_state.decision == Some(RoundValue { value: v, round: q }), None => d.round_state.decision is None },
{
    ((d.height(), d.round(), d.step()), (d.step_is_propose(), d.step_is_prevote(), d.step_is_precommit(), d.step_is_commit()), d.decided_value())
}

pub fn driver_lends<'a, Ctx: Context>(d: &'a Driver<Ctx>) -> (r: (&'a VoteKeeper<Ctx>, &'a ProposalKeeper<Ctx>, &'a RoundState<Ctx>, &'a Ctx::Address, &'a Ctx::ValidatorSet))
    ensures *r.0 == d.vote_keeper, *r.1 == d.proposal_keeper, *r.2 == d.round_state, *r.3 == d.address, *r.4 == d.validator_set,
{
    (d.votes(), d.proposals(), d.round_state(), d.address(), d.validator_set())
}

pub fn driver_last<'a, Ctx: Context>(d: &'a Driver<Ctx>) -> (r: (Option<&'a RoundValue<Ctx::Value>>, Option<&'a Ctx::Address>, Option<&'a Vote<Ctx>>, Option<&'a Vote<Ctx>>, Option<&'a EnterRoundCertificate<Ctx>>))
    ensures
        r.0 is Some == d.round_state.valid is Some, r.0 matches Some(x) ==> d.round_state.valid == Some(*x),
        r.1 is Some == d.proposer is Some, r.1 matches Some(x) ==> d.proposer == Some(*x),
        r.2 is Some == d.last_prevote is Some, r.2 matches Some(x) ==> d.last_prevote == Some(*x),
        r.3 is Some == d.last_precommit is Some, r.3 matches Some(x) ==> d.last_precommit == Some(*x),
        r.4 is Some == d.round_certificate is Some, r.4 matches Some(x) ==> d.round_certificate == Some(*x),
{
    (d.valid_value(), d.proposer_address(), d.last_prevote(), d.last_precommit(), d.round_certificate())
}

pub fn driver_pending<'a, Ctx: Context>(d: &'a Driver<Ctx>) -> (r: &'a Vec<(Round, super::state_machine::input::Input<Ctx>)>)
    ensures *r == d.pending_inputs, d.wf() ==> r@.len() == 0,
{
    d.pending_inputs()
}

pub fn driver_proposer<'a, Ctx: Context>(d: &'a Driver<Ctx>) -> (r: Result<&'a Validator<Ctx::Address>, Error<Ctx>>)
    ensures
        r is Ok == (d.proposer is Some && member(powers(d.validator_set.vals()), d.proposer->Some_0)),
        r matches Ok(v) ==> d.proposer == Some(v.address) && d.validator_set.vals().contains(*v),
        r matches Err(e) ==> e == (match d.proposer { None => Error::<Ctx>::NoProposer(d.round_state.height, d.round_state.round), Some(p) => Error::<Ctx>::ProposerNotFound(p) }),
{
    d.get_proposer()
}

pub fn driver_certificates<'a, Ctx: Context>(d: &'a Driver<Ctx>, round: Round, id: &ValueId<Ctx>) -> (r: (Option<&'a ExtendedCommitCertificate<Ctx>>, Option<&'a PolkaCertificate<Ctx>>, Vec<SignedVote<Ctx>>))
    requires d.wf(),
    ensures
        r.0 matches Some(c) ==> d.vote_keeper.commit_certificates.spec_get(round) == Some(*c) && c.value_id == *id,
        r.0 is None ==> (d.vote_keeper.commit_certificates.spec_get(round) matches Some(c) ==> c.value_id != *id),
        r.1 matches Some(c) ==> d.vote_keeper.polka(round) == Some(*c) && c.value_id == *id,
        r.1 is None ==> (d.vote_keeper.polka(round) matches Some(c) ==> c.value_id != *id),
        r.2@ == d.vote_keeper.kv(round).filter(|v: SignedVote<Ctx>| v.message.typ == VoteType::Precommit && v.message.value == NilOrVal::Val(*id)),
{
    let r = (d.commit_certificate(round, id), d.polka_certificate(round, id), d.restore_precommits(round, id));
    proof {
        let f = |v: SignedVote<Ctx>| v.message.typ == VoteType::Precommit && v.message.value == NilOrVal::Val(*id);
        assert(votes_for::<Ctx>(VoteType::Precommit, NilOrVal::Val(*id)) =~= f);
    }
    r
}

pub fn driver_proposals<'a, Ctx: Context>(d: &'a Driver<Ctx>, round: Round, id: ValueId<Ctx>) -> (r: (Option<&'a (SignedProposal<Ctx>, Validity)>, Option<&'a SignedProposal<Ctx>>, Vec<(SignedProposal<Ctx>, Validity)>))
    requires d.wf(),
    ensures
        r.0 is Some == first_for::<Ctx>(d.proposal_keeper, round, id) is Some, r.0 matches Some(x) ==> first_for::<Ctx>(d.proposal_keeper, round, id) == Some(*x),
        r.1 is Some == (first_for::<Ctx>(d.proposal_keeper, round, id) is Some && first_for::<Ctx>(d.proposal_keeper, round, id)->Some_0.1 == Validity::Valid),
        r.1 matches Some(p) ==> first_for::<Ctx>(d.proposal_keeper, round, id) == Some((*p, Validity::Valid)),
        r.2@ == d.proposal_keeper.props(round),
{
    let i = id.clone();
    (d.proposal_and_validity_for_round_and_value(round, id), d.valid_proposal_for_round_and_value(round, i), d.proposals_and_validities_for_round(round))
}

// ---------------------------------------------------------------
// The vote keeper the driver lends
// ---------------------------------------------------------------

pub fn keeper_votes<'a, Ctx: Context>(k: &'a VoteKeeper<Ctx>, vote: &SignedVote<Ctx>) -> (r: (bool, Option<&'a SignedVote<Ctx>>, bool, bool, bool))
    requires k.wf(),
    ensures ({
        let a = vote.message.validator_address;
        let kv = k.kv(vote.message.round);
        let i = idx::<Ctx>(kv, vote.message.typ, a);
        let clash = i >= 0 && kv[i].message.value != vote.message.value;
        // stored already, extension and all
        &&& r.0 == (i >= 0 && kv[i].message.value == vote.message.value && !(kv[i].message.extension is None && vote.message.extension is Some))
        &&& r.1 is Some == clash && (r.1 matches Some(e) ==> *e == kv[i])
        &&& r.2 == in_pairs(k.evidence.pairs(a), *vote)
        &&& r.3 == (clash && k.evidence.pairs(a).len() >= 3)
        &&& r.4 == (clash && !in_pairs(k.evidence.pairs(a), *vote) && k.evidence.pairs(a).len() < 3)
    }),
{
    (k.has_vote(vote), k.conflicting_vote(vote), k.has_equivocation_evidence(vote), k.is_saturated_conflict(vote), k.can_record_equivocation(vote))
}

/// Whether a quorum of the round's stored votes, by voting power, is for a value, for nil, or for anything. That no threshold is
/// reached is not a threshold to meet.
pub fn keeper_thresholds<Ctx: Context>(k: &VoteKeeper<Ctx>, round: Round, typ: VoteType, id: ValueId<Ctx>) -> (r: (bool, bool, bool, bool, u64))
    requires k.wf(),
    ensures
        r.0 == quorum(k.vals(), casts::<Ctx>(k.kv(round), typ, NilOrVal::Val(id))), r.1 == quorum(k.vals(), casts::<Ctx>(k.kv(round), typ, NilOrVal::Nil)),
        r.2 == quorum(k.vals(), voted::<Ctx>(k.kv(round), typ)), !r.3, r.4 == total(k.vals()),
{
    (k.is_threshold_met(&round, typ, Threshold::Value(id)), k.is_threshold_met(&round, typ, Threshold::Nil), k.is_threshold_met(&round, typ, Threshold::Any),
        k.is_threshold_met(&round, typ, Threshold::Unreached), k.total_weight())
}

pub fn keeper_round<'a, Ctx: Context>(k: &'a VoteKeeper<Ctx>, round: Round) -> (r: (Option<&'a PerRound<Ctx>>, Option<&'a ExtendedCommitCertificate<Ctx>>))
    requires k.wf(),
    ensures
        match r.0 { Some(p) => p.received_votes@ == k.kv(round) && p.polka_certificate == k.polka(round), None => k.kv(round).len() == 0 && k.polka(round) is None },
        match r.1 { Some(c) => k.commit_certificates.spec_get(round) == Some(*c), None => k.commit_certificates.spec_get(round) is None },
{
    (k.per_round(round), k.commit_certificate_for_round(round))
}

/// What a round of the keeper lets its host read. A round without votes may have no entry.
pub fn keeper_round_reads<'a, Ctx: Context>(k: &'a VoteKeeper<Ctx>, round: Round, typ: VoteType, address: &Ctx::Address, id: &ValueId<Ctx>)
    -> (r: Option<(Option<&'a SignedVote<Ctx>>, &'a Vec<SignedVote<Ctx>>, Vec<SignedVote<Ctx>>, Option<&'a PolkaCertificate<Ctx>>)>)
    requires k.wf(),
    ensures match r {
        Some(x) => {
            &&& x.0 matches Some(v) ==> k.kv(round).contains(*v) && v.message.typ == typ && v.message.validator_address == *address
            &&& x.0 is None ==> forall|i: int| 0 <= i < k.kv(round).len() ==> !((#[trigger] k.kv(round)[i]).message.typ == typ && k.kv(round)[i].message.validator_address == *address)
            &&& x.1@ == k.kv(round)
            &&& x.2@ == k.kv(round).filter(|v: SignedVote<Ctx>| v.message.typ == VoteType::Precommit && v.message.value == NilOrVal::Val(*id))
            &&& match x.3 { Some(c) => k.polka(round) == Some(*c), None => k.polka(round) is None }
        },
        None => k.kv(round).len() == 0 && k.polka(round) is None,
    },
{
    match k.per_round(round) {
        Some(p) => {
            let ghost kv = k.kv(round);
            proof {
                k.lemma_kv(round);
                lemma_idx::<Ctx>(kv, typ, *address);
                let f = |v: SignedVote<Ctx>| v.message.typ == VoteType::Precommit && v.message.value == NilOrVal::Val(*id);
                assert(votes_for::<Ctx>(VoteType::Precommit, NilOrVal::Val(*id)) =~= f);
            }
            let x = (p.get_vote(typ, address), p.received_votes(), p.precommits_for_value(id), p.polka_certificate());
            proof {
                if x.0 is None {
                    assert forall|i: int| 0 <= i < kv.len() implies !((#[trigger] kv[i]).message.typ == typ && kv[i].message.validator_address == *address) by { assert(!is_vote::<Ctx>(kv[i], typ, *address)); }
                } else { assert(kv.contains(kv[idx::<Ctx>(kv, typ, *address)])); }
            }
            Some(x)
        },
        None => None,
    }
}

/// The certificates by value, and the evidence.
pub fn keeper_shows<'a, Ctx: Context>(k: &'a VoteKeeper<Ctx>, round: Round, id: &ValueId<Ctx>) -> (r: (Option<&'a ExtendedCommitCertificate<Ctx>>, Option<&'a PolkaCertificate<Ctx>>, &'a VoteEvidenceMap<Ctx>))
    requires k.wf(),
    ensures
        r.0 matches Some(c) ==> k.commit_certificates.spec_get(round) == Some(*c) && c.value_id == *id,
        r.0 is None ==> (k.commit_certificates.spec_get(round) matches Some(c) ==> c.value_id != *id),
        r.1 matches Some(c) ==> k.polka(round) == Some(*c) && c.value_id == *id,
        r.1 is None ==> (k.polka(round) matches Some(c) ==> c.value_id != *id),
        *r.2 == k.evidence, r.2.wf(),
{
    (k.commit_certificate(round, id), k.polka_certificate(round, id), k.evidence())
}

/// A keeper of one's own, as the driver begins a height with.
pub fn keeper_new<Ctx: Context>(vs: Ctx::ValidatorSet, params: ThresholdParams) -> (r: VoteKeeper<Ctx>)
    requires params.quorum.numerator == 2, params.quorum.denominator == 3, params.honest.numerator == 1, params.honest.denominator == 3,
    ensures
        r.wf(), r.validator_set == vs, r.threshold_params == params, r.vals() == powers(vs.vals()),
        forall|q: Round| (#[trigger] r.kv(q)).len() == 0, forall|q: Round, o: VKOutput<ValueId<Ctx>>| !#[trigger] r.said(q, o), forall|q: Round| (#[trigger] r.polka(q)) is None,
        forall|q: Round| (#[trigger] r.commit_certificates.spec_get(q)) is None, forall|a: Ctx::Address| (#[trigger] r.evidence.pairs(a)).len() == 0,
{
    VoteKeeper::new(vs, params)
}

/// One vote, by itself or from a certificate.
pub fn keeper_applies<Ctx: Context>(k: &mut VoteKeeper<Ctx>, vote: SignedVote<Ctx>, now: Round, certified: bool) -> (r: Option<VKOutput<ValueId<Ctx>>>)
    requires old(k).wf(),
    ensures k.wf(), vote_applied::<Ctx>(*old(k), *k, vote, now, certified, r),
{
    if certified { k.apply_vote_from_certificate(vote, now) } else { k.apply_vote(vote, now) }
}

/// A commit certificate takes the place of the one held for its round, and nothing else changes.
pub fn keeper_stores<Ctx: Context>(k: &mut VoteKeeper<Ctx>, x: ExtendedCommitCertificate<Ctx>)
    requires old(k).wf(),
    ensures
        k.wf(), k.commit_certificates.spec_get(x.round) == Some(x), forall|q: Round| q != x.round ==> #[trigger] k.commit_certificates.spec_get(q) == old(k).commit_certificates.spec_get(q),
        *k == (VoteKeeper::<Ctx> { commit_certificates: k.commit_certificates, ..*old(k) }),
{
    k.store_commit_certificate(x)
}

/// The two calls about evidence change the evidence alone.
pub fn keeper_compares<Ctx: Context>(k: &mut VoteKeeper<Ctx>, vote: SignedVote<Ctx>) -> (r: Option<DoubleVote<Ctx>>)
    requires old(k).wf(),
    ensures
        k.wf(), *k == (VoteKeeper::<Ctx> { evidence: k.evidence, ..*old(k) }),
        ({
            let a = vote.message.validator_address;
            let kv = old(k).kv(vote.message.round);
            let ps = old(k).evidence.pairs(a);
            let i = idx::<Ctx>(kv, vote.message.typ, a);
            let new = i >= 0 && kv[i].message.value != vote.message.value && !in_pairs(ps, vote) && ps.len() < 3;
            &&& r == (if new { Some((kv[i], vote)) } else { None })
            &&& k.evidence.pairs(a) == (if new { ps.push((kv[i], vote)) } else { ps })
            &&& forall|b: Ctx::Address| b != a ==> #[trigger] k.evidence.pairs(b) == old(k).evidence.pairs(b)
        }),
{
    k.detect_equivocation(vote)
}

pub fn keeper_takes<Ctx: Context>(k: &mut VoteKeeper<Ctx>) -> (r: VoteEvidenceMap<Ctx>)
    requires old(k).wf(),
    ensures r == old(k).evidence, r.wf(), k.wf(), *k == (VoteKeeper::<Ctx> { evidence: k.evidence, ..*old(k) }), forall|a: Ctx::Address| (#[trigger] k.evidence.pairs(a)).len() == 0,
{
    k.take_evidence()
}

// ---------------------------------------------------------------
// The proposal keeper the driver lends
// ---------------------------------------------------------------

pub fn proposals_new<Ctx: Context>() -> (r: ProposalKeeper<Ctx>)
    ensures r.wf(), forall|q: Round| (#[trigger] r.props(q)).len() == 0, forall|a: Ctx::Address| (#[trigger] r.evidence.pairs(a)).len() == 0,
{
    ProposalKeeper::new()
}

pub fn proposals_read<'a, Ctx: Context>(k: &'a ProposalKeeper<Ctx>, round: Round, id: ValueId<Ctx>) -> (r: (Option<&'a (SignedProposal<Ctx>, Validity)>, Vec<(SignedProposal<Ctx>, Validity)>, &'a ProposalEvidenceMap<Ctx>))
    requires k.wf(),
    ensures
        r.0 is Some == first_for::<Ctx>(*k, round, id) is Some, r.0 matches Some(x) ==> first_for::<Ctx>(*k, round, id) == Some(*x),
        r.1@ == k.props(round), *r.2 == k.evidence, r.2.wf(),
{
    (k.get_proposal_and_validity_for_round_and_value(round, id), k.get_proposals_and_validities_for_round(round), k.evidence())
}

/// A proposal of the round's proposer is stored, and a second message of the round is reported.
pub fn proposals_store<Ctx: Context>(k: &mut ProposalKeeper<Ctx>, p: SignedProposal<Ctx>, ok: Validity) -> (r: StoreProposalResult<Ctx>)
    requires old(k).wf(), old(k).props(p.message.round).len() > 0 ==> old(k).props(p.message.round)[0].0.message.validator_address == p.message.validator_address,
    ensures
        k.wf(), k.evidence == old(k).evidence, k.props(p.message.round) == stored::<Ctx>(old(k).props(p.message.round), p, ok),
        forall|q: Round| q != p.message.round ==> #[trigger] k.props(q) == old(k).props(q),
        r == stored_result::<Ctx>(old(k).props(p.message.round), p, ok),
{
    k.store_proposal(p, ok)
}

pub fn proposals_record<Ctx: Context>(k: &mut ProposalKeeper<Ctx>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>) -> (r: bool)
    requires old(k).wf(),
    ensures k.wf(), k.per_round == old(k).per_round, evidence_added::<Ctx>(old(k).evidence, k.evidence, x, y, r),
{
    k.record_evidence(x, y)
}

pub fn proposals_take<Ctx: Context>(k: &mut ProposalKeeper<Ctx>) -> (r: ProposalEvidenceMap<Ctx>)
    requires old(k).wf(),
    ensures r == old(k).evidence, r.wf(), k.wf(), k.per_round == old(k).per_round, forall|a: Ctx::Address| (#[trigger] k.evidence.pairs(a)).len() == 0,
{
    k.take_evidence()
}

// ---------------------------------------------------------------
// The evidence, lent or handed over
// ---------------------------------------------------------------

/// Whether there is any, how many validators it is about, what there is on one of them, and whether that is all that is kept.
pub fn vote_evidence_reads<'a, Ctx: Context>(e: &'a VoteEvidenceMap<Ctx>, a: &Ctx::Address) -> (r: (bool, usize, Option<&'a Vec<DoubleVote<Ctx>>>, bool))
    requires e.wf(),
    ensures
        r.0 == (forall|x: Ctx::Address| (#[trigger] e.pairs(x)).len() == 0),
        exists|who: Seq<Ctx::Address>| #[trigger] who.no_duplicates() && who.len() == r.1 && forall|x: Ctx::Address| #[trigger] who.contains(x) == (e.pairs(x).len() > 0),
        match r.2 { Some(v) => v@ == e.pairs(*a) && v@.len() > 0, None => e.pairs(*a).len() == 0 },
        r.3 == (e.pairs(*a).len() >= 3),
{
    let r = (e.is_empty(), e.len(), e.get(a), e.is_full(a));
    proof {
        e.lemma_accused();
        let who = e.accused();
        if r.0 { assert forall|x: Ctx::Address| (#[trigger] e.pairs(x)).len() == 0 by { assert(!who.contains(x)); } }
        else { assert(who.contains(who[0])); assert(e.pairs(who[0]).len() > 0); }
        assert(who.no_duplicates());
    }
    r
}

pub fn proposal_evidence_reads<'a, Ctx: Context>(e: &'a ProposalEvidenceMap<Ctx>, a: &Ctx::Address) -> (r: (bool, usize, Option<&'a Vec<DoubleProposal<Ctx>>>))
    requires e.wf(),
    ensures
        r.0 == (forall|x: Ctx::Address| (#[trigger] e.pairs(x)).len() == 0),
        exists|who: Seq<Ctx::Address>| #[trigger] who.no_duplicates() && who.len() == r.1 && forall|x: Ctx::Address| #[trigger] who.contains(x) == (e.pairs(x).len() > 0),
        match r.2 { Some(v) => v@ == e.pairs(*a) && v@.len() > 0, None => e.pairs(*a).len() == 0 },
{
    let r = (e.is_empty(), e.len(), e.get(a));
    proof {
        e.lemma_accused();
        let who = e.accused();
        if r.0 { assert forall|x: Ctx::Address| (#[trigger] e.pairs(x)).len() == 0 by { assert(!who.contains(x)); } }
        else { assert(who.contains(who[0])); assert(e.pairs(who[0]).len() > 0); }
        assert(who.no_duplicates());
    }
    r
}

// ---------------------------------------------------------------
// Certificates and rounds
// ---------------------------------------------------------------

/// Trimming a commit certificate drops the extensions, and each address keeps the signature of its vote.
pub fn certificate_trimmed<Ctx: Context>(x: &ExtendedCommitCertificate<Ctx>) -> (r: CommitCertificate<Ctx>)
    ensures
        r.height == x.height, r.round == x.round, r.value_id == x.value_id, r.commit_signatures@.len() == x.commit_signatures@.len(),
        forall|i: int| 0 <= i < x.commit_signatures@.len() ==> (#[trigger] r.commit_signatures@[i]).address == x.commit_signatures@[i].address && r.commit_signatures@[i].signature == x.commit_signatures@[i].signature,
{
    x.trim_vote_extensions()
}

/// A polka certificate made of votes: those prevotes for the value, each with its own signature, in their order. And back.
pub fn polka_certificate_of<Ctx: Context>(ctx: &Ctx, h: Ctx::Height, round: Round, id: ValueId<Ctx>, votes: Vec<SignedVote<Ctx>>) -> (r: (PolkaCertificate<Ctx>, Vec<SignedVote<Ctx>>))
    ensures
        r.0.height == h, r.0.round == round, r.0.value_id == id,
        ({
            let those = votes@.filter(|v: SignedVote<Ctx>| v.message.typ == VoteType::Prevote && v.message.height == h && v.message.round == round && v.message.value == NilOrVal::Val(id));
            &&& r.0.polka_signatures@.len() == those.len() && r.1@.len() == those.len()
            &&& forall|i: int| 0 <= i < those.len() ==> (#[trigger] r.0.polka_signatures@[i]).address == those[i].message.validator_address && r.0.polka_signatures@[i].signature == those[i].signature
            &&& forall|i: int| 0 <= i < those.len() ==> #[trigger] r.1@[i] == (SignedMessage { message: Vote { extension: None, ..those[i].message }, signature: those[i].signature })
        }),
{
    let ghost p = |v: SignedVote<Ctx>| v.message.typ == VoteType::Prevote && v.message.height == h && v.message.round == round && v.message.value == NilOrVal::Val(id);
    let c = PolkaCertificate::new(h, round, id, votes);
    let vs = c.votes(ctx);
    proof {
        assert(says::<Ctx>(VoteType::Prevote, h, round, NilOrVal::Val(id)) =~= p);
        let those = votes@.filter(p);
        lemma_filtered::<Ctx>(votes@, p);
        assert forall|i: int| 0 <= i < those.len() implies #[trigger] vs@[i] == (SignedMessage { message: Vote { extension: None, ..those[i].message }, signature: those[i].signature }) by {
            assert(p(those[i]));
            assert(c.polka_signatures@[i] == polka_sig::<Ctx>(those[i]));
        }
    }
    (c, vs)
}

pub fn commit_signature<Ctx: Context>(address: Ctx::Address, signature: Ctx::Signature) -> (r: CommitSignature<Ctx>)
    ensures r.address == address && r.signature == signature,
{
    CommitSignature::new(address, signature)
}

pub fn polka_signature<Ctx: Context>(address: Ctx::Address, signature: Ctx::Signature) -> (r: PolkaSignature<Ctx>)
    ensures r.address == address && r.signature == signature,
{
    PolkaSignature::new(address, signature)
}

pub fn extended_commit_signature<Ctx: Context>(address: Ctx::Address, signature: Ctx::Signature, extension: Option<SignedExtension<Ctx>>) -> (r: ExtendedCommitSignature<Ctx>)
    ensures r.address == address && r.signature == signature && r.extension == extension,
{
    ExtendedCommitSignature::new(address, signature, extension)
}

/// The certificates for entering a round, made of votes or of a commit certificate: each address with its vote's signature.
pub fn round_signatures_of<Ctx: Context>(h: Ctx::Height, round: Round, typ: RoundCertificateType, votes: Vec<SignedVote<Ctx>>) -> (r: RoundCertificate<Ctx>)
    ensures
        r.height == h, r.round == round, r.cert_type == typ, r.round_signatures@.len() == votes@.len(),
        forall|i: int| 0 <= i < votes@.len() ==> #[trigger] r.round_signatures@[i]
            == (RoundSignature::<Ctx> { vote_type: votes@[i].message.typ, value_id: votes@[i].message.value, address: votes@[i].message.validator_address, signature: votes@[i].signature }),
{
    RoundCertificate::new_from_votes(h, round, typ, votes)
}

pub fn round_certificate_of<Ctx: Context>(h: Ctx::Height, enter: Round, round: Round, typ: RoundCertificateType, votes: Vec<SignedVote<Ctx>>) -> (r: EnterRoundCertificate<Ctx>)
    ensures
        r.enter_round == enter, r.certificate.height == h, r.certificate.round == round, r.certificate.cert_type == typ, r.certificate.round_signatures@.len() == votes@.len(),
        forall|i: int| 0 <= i < votes@.len() ==> #[trigger] r.certificate.round_signatures@[i]
            == (RoundSignature::<Ctx> { vote_type: votes@[i].message.typ, value_id: votes@[i].message.value, address: votes@[i].message.validator_address, signature: votes@[i].signature }),
{
    EnterRoundCertificate::new_from_votes(h, enter, round, typ, votes)
}

pub fn round_certificate_from<Ctx: Context>(x: &CommitCertificate<Ctx>, typ: RoundCertificateType, enter: Round) -> (r: EnterRoundCertificate<Ctx>)
    ensures
        r.enter_round == enter, r.certificate.height == x.height, r.certificate.round == x.round, r.certificate.cert_type == typ, r.certificate.round_signatures@.len() == x.commit_signatures@.len(),
        forall|i: int| 0 <= i < x.commit_signatures@.len() ==> #[trigger] r.certificate.round_signatures@[i]
            == (RoundSignature::<Ctx> { vote_type: VoteType::Precommit, value_id: NilOrVal::Val(x.value_id), address: x.commit_signatures@[i].address, signature: x.commit_signatures@[i].signature }),
{
    EnterRoundCertificate::from_commit_certificate(x, typ, enter)
}

/// Votes and proposals, field by field.
pub fn vote_reads<'a, Ctx: Context>(v: &'a Vote<Ctx>) -> (r: ((VoteType, &'a Ctx::Height, Round), (&'a NilOrVal<ValueId<Ctx>>, &'a Ctx::Address, Option<&'a SignedExtension<Ctx>>)))
    ensures
        r.0.0 == v.typ, *r.0.1 == v.height, r.0.2 == v.round, *r.1.0 == v.value, *r.1.1 == v.validator_address,
        r.1.2 is Some == v.extension is Some, r.1.2 matches Some(e) ==> v.extension == Some(*e),
{
    ((v.vote_type(), v.height(), v.round()), (v.value(), v.validator_address(), v.extension()))
}

pub fn proposal_reads<'a, Ctx: Context>(p: &'a Proposal<Ctx>, ok: Validity) -> (r: ((&'a Ctx::Height, Round, &'a Ctx::Value), (Round, &'a Ctx::Address, bool)))
    ensures *r.0.0 == p.height, r.0.1 == p.round, *r.0.2 == p.value, r.1.0 == p.pol_round, *r.1.1 == p.validator_address, r.1.2 == (ok == Validity::Valid),
{
    ((p.height(), p.round(), p.value()), (p.pol_round(), p.validator_address(), ok.is_valid()))
}

pub fn vote_made<Ctx: Context>(ctx: &Ctx, typ: VoteType, h: Ctx::Height, round: Round, value: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, e: Option<SignedExtension<Ctx>>, signature: Ctx::Signature) -> (r: SignedVote<Ctx>)
    ensures r == (SignedMessage { message: Vote::<Ctx> { typ, height: h, round, value, validator_address: a, extension: e }, signature }),
{
    let v = match typ { VoteType::Prevote => new_prevote(ctx, h, round, value, a), VoteType::Precommit => new_precommit(ctx, h, round, value, a) };
    let v = match e { Some(e) => v.extend(e), None => v };
    SignedMessage::new(v, signature)
}

pub fn proposal_made<Ctx: Context>(ctx: &Ctx, h: Ctx::Height, round: Round, value: Ctx::Value, pol_round: Round, a: Ctx::Address, signature: Ctx::Signature) -> (r: SignedProposal<Ctx>)
    ensures r == (SignedMessage { message: Proposal::<Ctx> { height: h, round, value, pol_round, validator_address: a }, signature }),
{
    SignedMessage::new(new_proposal(ctx, h, round, value, pol_round, a), signature)
}

/// Rounds: `Nil` counts as -1 and comes before round 0.
pub fn round_reads(a: Round, b: Round) -> (r: (i64, bool, bool, bool, bool))
    ensures
        r.0 == (match a { Round::Nil => -1, Round::Some(x) => x as int }), r.1 == (a is Some), r.2 == (a is Nil),
        r.3 == (match (a, b) { (_, Round::Nil) => false, (Round::Nil, _) => true, (Round::Some(x), Round::Some(y)) => x < y }), r.4 == (r.3 || a == b),
{
    (a.as_i64(), a.is_defined(), a.is_nil(), a.lt(&b), a.le(&b))
}

pub fn round_next(a: Round) -> (r: Round)
    requires a != Round::Some(0xffff_ffff),
    ensures r == (match a { Round::Nil => Round::Some(0), Round::Some(x) => Round::Some((x + 1) as u32) }),
{
    a.increment()
}

// ---------------------------------------------------------------
// The parts: every other public function of the port, whoever may call it
// ---------------------------------------------------------------

/// Constructors and fields of the small types.
pub fn small_types<'a, Ctx: Context>(numerator: u64, denominator: u64, n: u32, v: &'a Validator<Ctx::Address>, x: Ctx::Value, r: Round) -> (o: (ThresholdParam, Round, &'a Ctx::Address, u64, RoundValue<Ctx::Value>))
    ensures
        o.0.numerator == numerator, o.0.denominator == denominator, o.1 == Round::Some(n), *o.2 == v.address, o.3 == v.voting_power, o.4.value == x, o.4.round == r,
{
    (ThresholdParam::new(numerator, denominator), Round::new(n), v.address(), v.voting_power(), RoundValue::new(x, r))
}

/// A signature in a round certificate says what its vote said.
pub fn round_signature<Ctx: Context>(typ: VoteType, value: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, signature: Ctx::Signature) -> (r: RoundSignature<Ctx>)
    ensures r.vote_type == typ, r.value_id == value, r.address == a, r.signature == signature,
{
    RoundSignature::new(typ, value, a, signature)
}

/// Taking a value's place, and copying a list.
pub fn helpers<T: Leaf>(dst: &mut T, src: T, v: &Vec<T>) -> (r: (T, Vec<T>))
    ensures r.0 == *old(dst), *dst == src, r.1@.len() == v@.len(), forall|i: int| 0 <= i < v@.len() ==> #[trigger] r.1@[i] == v@[i],
{
    (replace(dst, src), clone_vec(v))
}

/// The order of the steps of a round.
pub open spec fn nth(s: Step) -> int { match s { Step::Unstarted => 0, Step::Propose => 1, Step::Prevote => 2, Step::Precommit => 3, Step::Commit => 4 } }

pub fn steps_ordered(a: Step, b: Step) -> (r: bool)
    ensures r == (nth(a) >= nth(b)),
{
    super::driver::mux::step_ge(a, b)
}

// --- maps and sets ---

/// No key is there twice.
pub open spec fn once_each<K, V>(e: Seq<(K, V)>) -> bool { forall|i: int, j: int| 0 <= i < j < e.len() ==> (#[trigger] e[i]).0 != (#[trigger] e[j]).0 }

pub fn map_new<K: Leaf, V>() -> (r: VecMap<K, V>)
    ensures r.entries@.len() == 0,
{
    VecMap::new()
}

/// Where the key is, and what is kept for it: nothing exactly when there is no such key.
pub fn map_reads<'a, K: Leaf, V>(m: &'a VecMap<K, V>, k: &K) -> (r: (Option<usize>, Option<&'a V>))
    requires once_each(m.entries@),
    ensures
        r.0 is None ==> forall|i: int| 0 <= i < m.entries@.len() ==> (#[trigger] m.entries@[i]).0 != *k,
        r.0 matches Some(i) ==> i < m.entries@.len() && m.entries@[i as int].0 == *k,
        r.1 is Some == r.0 is Some, r.1 matches Some(v) ==> *v == m.entries@[r.0->Some_0 as int].1,
{
    proof { maps_fixed(*m, *k, m.entries@[0].1); }
    (m.position(k), m.get(k))
}

/// The key has the value, and every other key what it had.
pub fn map_insert<K: Leaf, V>(m: &mut VecMap<K, V>, k: K, v: V)
    requires once_each(old(m).entries@),
    ensures once_each(m.entries@), forall|q: K, w: V| #[trigger] m.entries@.contains((q, w)) == (if q == k { w == v } else { old(m).entries@.contains((q, w)) }),
{
    m.insert(k, v);
    proof {
        maps_fixed(*m, k, v);
        assert forall|q: K, w: V| #[trigger] m.entries@.contains((q, w)) == (if q == k { w == v } else { old(m).entries@.contains((q, w)) }) by {
            maps_fixed(*m, q, w);
            maps_fixed(*old(m), q, w);
            assert(m.spec_get(q) == (if q == k { Some(v) } else { old(m).spec_get(q) }));
        }
    }
}

/// The key is gone, and what it had is handed over; every other key has what it had.
pub fn map_remove<K: Leaf, V>(m: &mut VecMap<K, V>, k: &K) -> (r: Option<V>)
    requires once_each(old(m).entries@),
    ensures
        r is None ==> m.entries@ == old(m).entries@,
        r is Some ==> m.entries@.len() == old(m).entries@.len() - 1,
        once_each(m.entries@), forall|q: K, w: V| #[trigger] m.entries@.contains((q, w)) == (q != *k && old(m).entries@.contains((q, w))),
        match r { Some(v) => old(m).entries@.contains((*k, v)), None => forall|i: int| 0 <= i < old(m).entries@.len() ==> (#[trigger] old(m).entries@[i]).0 != *k },
{
    let r = m.remove(k);
    proof {
        let none = old(m).entries@[0].1;
        maps_fixed(*m, *k, none);
        maps_fixed(*old(m), *k, if r is Some { r->Some_0 } else { none });
        assert forall|q: K, w: V| #[trigger] m.entries@.contains((q, w)) == (q != *k && old(m).entries@.contains((q, w))) by {
            maps_fixed(*m, q, w);
            maps_fixed(*old(m), q, w);
            assert(m.spec_get(q) == (if q == *k { None } else { old(m).spec_get(q) }));
        }
    }
    r
}

pub fn set_new<K: Leaf>() -> (r: VecSet<K>)
    ensures r.items@.len() == 0,
{
    VecSet::new()
}

/// Whether it was there before, whether it was added, and that it is there now with all that was.
pub fn set_adds<K: Leaf>(s: &mut VecSet<K>, k: K) -> (r: (bool, bool))
    ensures r.0 == old(s).items@.contains(k), r.1 == !r.0, forall|q: K| #[trigger] s.items@.contains(q) == (q == k || old(s).items@.contains(q)),
{
    let had = s.contains(&k);
    let new = s.insert(k);
    proof { assert forall|q: K| #[trigger] s.items@.contains(q) == (q == k || old(s).items@.contains(q)) by { assert(s.has(q) == (q == k || old(s).has(q))); } }
    (had, new)
}

// --- the counters ---

pub fn weights_new<V: Leaf>() -> (r: ValuesWeights<V>)
    ensures r.wf(), r.value_weights.entries@.len() == 0, forall|v: V| #[trigger] r.wt(v) == 0,
{
    ValuesWeights::new()
}

/// One value's weight grows, and is what is returned.
pub fn weights_add<V: Leaf>(w: &mut ValuesWeights<V>, v: V, by: u64) -> (r: u64)
    requires old(w).wf(), old(w).wt(v) + by <= u64::MAX,
    ensures w.wf(), r == w.wt(v), w.wt(v) == old(w).wt(v) + by, forall|q: V| q != v ==> #[trigger] w.wt(q) == old(w).wt(q),
{
    w.add(v, by)
}

/// It shrinks. A value without weight stays without.
pub fn weights_sub<V: Leaf>(w: &mut ValuesWeights<V>, v: &V, by: u64) -> (r: u64)
    requires old(w).wf(), old(w).wt(*v) == 0 || by <= old(w).wt(*v), old(w).wt(*v) == 0 && by > 0 ==> old(w).value_weights.spec_get(*v) is None,
    ensures w.wf(), r == w.wt(*v), w.wt(*v) == (if old(w).wt(*v) == 0 { 0 } else { old(w).wt(*v) - by }), forall|q: V| q != *v ==> #[trigger] w.wt(q) == old(w).wt(q),
{
    w.sub(v, by)
}

/// One value's weight, and the sum of all.
pub fn weights_read<V: Leaf>(w: &ValuesWeights<V>, v: &V) -> (r: (u64, u64))
    requires w.wf(), weight_sum(w.value_weights.entries@) <= u64::MAX,
    ensures r.0 == w.wt(*v), r.1 == weight_sum(w.value_weights.entries@),
{
    (w.get(v), w.sum())
}

/// The count of the votes of one type: nothing at first.
pub fn count_new<Ctx: Context>() -> (r: VoteCount<Ctx>)
    ensures forall|vals: Seq<(Ctx::Address, nat)>, k: VoteType| #[trigger] count_ok::<Ctx>(r, vals, Seq::empty(), k),
{
    VoteCount::new()
}

/// A validator's first vote of the type counts with the validator's voting power. The weight returned is what its value has now.
pub fn count_add<Ctx: Context>(c: &mut VoteCount<Ctx>, vote: &Vote<Ctx>, weight: u64, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>, Ghost(v): Ghost<SignedVote<Ctx>>) -> (r: u64)
    requires
        count_ok::<Ctx>(*old(c), vals, kv, vote.typ), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX, vals.contains((vote.validator_address, weight as nat)), v.message == *vote,
        forall|i: int| 0 <= i < kv.len() ==> !((#[trigger] kv[i]).message.typ == vote.typ && kv[i].message.validator_address == vote.validator_address),
    ensures count_ok::<Ctx>(*c, vals, kv.push(v), vote.typ), r == power(vals, casts::<Ctx>(kv.push(v), vote.typ, vote.value)),
{
    proof {
        places_fixed::<Ctx>(kv, vote.typ, vote.validator_address, 0);
        lemma_idx::<Ctx>(kv, vote.typ, vote.validator_address);
        assert(added::<Ctx>(kv, v, false) == kv.push(v));
    }
    let r = c.add(vote, weight, Ghost(vals), Ghost(kv), Ghost(v));
    proof { assert(c.values_weights.wt(vote.value) == tally::<Ctx>(vals, kv.push(v), vote.typ, vote.value)); }
    r
}

/// A validator's vote is replaced by one for another value, and its weight goes with it.
pub fn count_replace<Ctx: Context>(c: &mut VoteCount<Ctx>, from: &NilOrVal<ValueId<Ctx>>, to: &NilOrVal<ValueId<Ctx>>, weight: u64, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>,
    Ghost(v): Ghost<SignedVote<Ctx>>, Ghost(i): Ghost<int>)
    requires
        count_ok::<Ctx>(*old(c), vals, kv, v.message.typ), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX, vals.contains((v.message.validator_address, weight as nat)),
        0 <= i < kv.len(), kv[i].message.typ == v.message.typ, kv[i].message.validator_address == v.message.validator_address, kv[i].message.value == *from, v.message.value == *to, *from != *to,
    ensures count_ok::<Ctx>(*c, vals, kv.update(i, v), v.message.typ),
{
    proof { places_fixed::<Ctx>(kv, v.message.typ, v.message.validator_address, i); }
    c.replace(from, to, weight, Ghost(vals), Ghost(kv), Ghost(v))
}

/// What a count says: the weight of a value, the sum, and whether it meets a threshold.
pub fn count_reads<Ctx: Context>(c: &VoteCount<Ctx>, id: &NilOrVal<ValueId<Ctx>>, x: ValueId<Ctx>, p: ThresholdParam, all: u64) -> (r: ((u64, u64), (bool, bool, bool, bool)))
    requires c.values_weights.wf(), weight_sum(c.values_weights.value_weights.entries@) <= u64::MAX,
    ensures ({
        let sum = weight_sum(c.values_weights.value_weights.entries@);
        &&& r.0.0 == c.values_weights.wt(*id) && r.0.1 == sum
        &&& r.1.0 == (c.values_weights.wt(NilOrVal::Val(x)) * p.denominator > all * p.numerator) && r.1.1 == (c.values_weights.wt(NilOrVal::Nil) * p.denominator > all * p.numerator)
        &&& r.1.2 == (sum * p.denominator > all * p.numerator) && !r.1.3
    }),
{
    ((c.get(id), c.sum()), (c.is_threshold_met(Threshold::Value(x), p, all), c.is_threshold_met(Threshold::Nil, p, all), c.is_threshold_met(Threshold::Any, p, all), c.is_threshold_met(Threshold::Unreached, p, all)))
}

/// The counts of a round's prevotes and precommits.
pub fn round_votes_new<Ctx: Context>() -> (r: RoundVotes<Ctx>)
    ensures forall|vals: Seq<(Ctx::Address, nat)>| #[trigger] votes_ok::<Ctx>(r, vals, Seq::empty()),
{
    RoundVotes::new()
}

pub fn round_votes_add<Ctx: Context>(c: &mut RoundVotes<Ctx>, vote: &Vote<Ctx>, weight: u64, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>, Ghost(v): Ghost<SignedVote<Ctx>>) -> (r: u64)
    requires
        votes_ok::<Ctx>(*old(c), vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX, vals.contains((vote.validator_address, weight as nat)), v.message == *vote,
        forall|i: int| 0 <= i < kv.len() ==> !((#[trigger] kv[i]).message.typ == vote.typ && kv[i].message.validator_address == vote.validator_address),
    ensures votes_ok::<Ctx>(*c, vals, kv.push(v)), r == power(vals, casts::<Ctx>(kv.push(v), vote.typ, vote.value)),
{
    proof {
        places_fixed::<Ctx>(kv, vote.typ, vote.validator_address, 0);
        lemma_idx::<Ctx>(kv, vote.typ, vote.validator_address);
        assert(added::<Ctx>(kv, v, false) == kv.push(v));
    }
    c.add_vote(vote, weight, Ghost(vals), Ghost(kv), Ghost(v))
}

pub fn round_votes_replace<Ctx: Context>(c: &mut RoundVotes<Ctx>, from: &NilOrVal<ValueId<Ctx>>, to: &NilOrVal<ValueId<Ctx>>, weight: u64, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>,
    typ: VoteType, Ghost(v): Ghost<SignedVote<Ctx>>, Ghost(i): Ghost<int>)
    requires
        votes_ok::<Ctx>(*old(c), vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX, vals.contains((v.message.validator_address, weight as nat)), typ == v.message.typ,
        0 <= i < kv.len(), kv[i].message.typ == typ, kv[i].message.validator_address == v.message.validator_address, kv[i].message.value == *from, v.message.value == *to, *from != *to,
    ensures votes_ok::<Ctx>(*c, vals, kv.update(i, v)),
{
    proof { places_fixed::<Ctx>(kv, typ, v.message.validator_address, i); }
    c.replace_vote(typ, from, to, weight, Ghost(vals), Ghost(kv), Ghost(v))
}

/// Exact voting power, by validator: of a value's votes of one type, of all of the type, and of a value's votes of both types added up.
pub fn round_votes_read<'a, Ctx: Context>(c: &'a RoundVotes<Ctx>, typ: VoteType, id: &NilOrVal<ValueId<Ctx>>, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>)
    -> (r: ((&'a VoteCount<Ctx>, &'a VoteCount<Ctx>), (u64, u64)))
    requires votes_ok::<Ctx>(*c, vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
    ensures *r.0.0 == c.prevotes, *r.0.1 == c.precommits, r.1.0 == power(vals, casts::<Ctx>(kv, typ, *id)), r.1.1 == power(vals, voted::<Ctx>(kv, typ)),
{
    ((c.prevotes(), c.precommits()), (c.get_weight(typ, id, Ghost(vals), Ghost(kv)), c.weight_sum(typ, Ghost(vals), Ghost(kv))))
}

pub fn round_votes_both<Ctx: Context>(c: &RoundVotes<Ctx>, id: &NilOrVal<ValueId<Ctx>>, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>) -> (r: u64)
    requires votes_ok::<Ctx>(*c, vals, kv), 2 * total(vals) <= u64::MAX,
    ensures r == power(vals, casts::<Ctx>(kv, VoteType::Prevote, *id)) + power(vals, casts::<Ctx>(kv, VoteType::Precommit, *id)),
{
    c.combined_weight(id, Ghost(vals), Ghost(kv))
}

pub fn round_votes_meet<Ctx: Context>(c: &RoundVotes<Ctx>, typ: VoteType, x: ValueId<Ctx>, p: ThresholdParam, all: u64, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>) -> (r: (bool, bool, bool, bool))
    requires votes_ok::<Ctx>(*c, vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
    ensures
        r.0 == (power(vals, casts::<Ctx>(kv, typ, NilOrVal::Val(x))) * p.denominator > all * p.numerator), r.1 == (power(vals, casts::<Ctx>(kv, typ, NilOrVal::Nil)) * p.denominator > all * p.numerator),
        r.2 == (power(vals, voted::<Ctx>(kv, typ)) * p.denominator > all * p.numerator), !r.3,
{
    (c.is_threshold_met(typ, Threshold::Value(x), p, all, Ghost(vals), Ghost(kv)), c.is_threshold_met(typ, Threshold::Nil, p, all, Ghost(vals), Ghost(kv)),
        c.is_threshold_met(typ, Threshold::Any, p, all, Ghost(vals), Ghost(kv)), c.is_threshold_met(typ, Threshold::Unreached, p, all, Ghost(vals), Ghost(kv)))
}

/// Who was heard in a round, with their voting power: each once, with the first weight given.
pub fn round_weights_new<A: Leaf>() -> (r: RoundWeights<A>)
    ensures r.map.wf(), forall|a: A| (#[trigger] r.map.spec_get(a)) is None,
{
    RoundWeights::new()
}

pub fn round_weights_set<A: Leaf>(w: &mut RoundWeights<A>, a: &A, weight: u64)
    requires old(w).map.wf(),
    ensures
        w.map.wf(), w.map.spec_get(*a) == (if old(w).map.spec_get(*a) is Some { old(w).map.spec_get(*a) } else { Some(weight) }),
        forall|b: A| b != *a ==> #[trigger] w.map.spec_get(b) == old(w).map.spec_get(b),
{
    w.set_once(a, weight)
}

pub fn round_weights_read<A: Leaf>(w: &RoundWeights<A>, a: &A) -> (r: (u64, u64))
    requires w.map.wf(), weight_sum(w.map.entries@) <= u64::MAX,
    ensures r.0 == (if w.map.spec_get(*a) is Some { w.map.spec_get(*a)->Some_0 } else { 0 }), r.1 == weight_sum(w.map.entries@),
{
    (w.get(a), w.sum())
}

// --- the evidence, as it is kept ---

pub fn vote_evidence_new<Ctx: Context>() -> (r: VoteEvidenceMap<Ctx>)
    ensures r.wf(), r.map.entries@.len() == 0, forall|a: Ctx::Address| (#[trigger] r.pairs(a)).len() == 0,
{
    VoteEvidenceMap::new()
}

/// Two votes of one validator for different values are kept against it, unless they are there, in either order, or three pairs are.
pub fn vote_evidence_add<Ctx: Context>(e: &mut VoteEvidenceMap<Ctx>, x: SignedVote<Ctx>, y: SignedVote<Ctx>)
    requires
        old(e).wf(), x.message.validator_address == y.message.validator_address, x.message.typ == y.message.typ, x.message.round == y.message.round, x.message.value != y.message.value,
    ensures ({
        let a = y.message.validator_address;
        let ps = old(e).pairs(a);
        &&& e.wf() && e.pairs(a) == (if super::votekeeper::evidence::has_pair(ps, x, y) || ps.len() >= 3 { ps } else { ps.push((x, y)) })
        &&& forall|b: Ctx::Address| b != a ==> #[trigger] e.pairs(b) == old(e).pairs(b)
    }),
{
    e.add(x, y)
}

pub fn proposal_evidence_new<Ctx: Context>() -> (r: ProposalEvidenceMap<Ctx>)
    ensures r.wf(), r.map.entries@.len() == 0, forall|a: Ctx::Address| (#[trigger] r.pairs(a)).len() == 0,
{
    ProposalEvidenceMap::new()
}

/// Two proposals, likewise. It is whoever sent the second that they are kept against, and the messages that are compared.
pub fn proposal_evidence_add<Ctx: Context>(e: &mut ProposalEvidenceMap<Ctx>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>) -> (r: bool)
    requires old(e).wf(),
    ensures ({
        let a = y.message.validator_address;
        let ps = old(e).pairs(a);
        let there = exists|i: int| 0 <= i < ps.len() && (((#[trigger] ps[i]).0.message == x.message && ps[i].1.message == y.message) || (ps[i].0.message == y.message && ps[i].1.message == x.message));
        &&& e.wf() && r == (!there && ps.len() < 3) && e.pairs(a) == (if r { ps.push((x, y)) } else { ps })
        &&& forall|b: Ctx::Address| b != a ==> #[trigger] e.pairs(b) == old(e).pairs(b)
    }),
{
    e.add(x, y)
}

// --- one round's votes and proposals ---

pub fn round_new<Ctx: Context>(expected: usize, Tracked(set): Tracked<&Ctx::ValidatorSet>) -> (r: PerRound<Ctx>)
    requires expected <= 2 * set.vals().len(),
    ensures
        r.received_votes@.len() == 0, r.polka_certificate is None, forall|o: VKOutput<ValueId<Ctx>>| !#[trigger] r.emitted_outputs.items@.contains(o),
        forall|vals: Seq<(Ctx::Address, nat)>, q: Round| #[trigger] r.wf(vals, q) && r.sound(vals, q),
{
    let r = PerRound::with_expected_number_of_votes(expected, Tracked(set));
    proof {
        assert forall|o: VKOutput<ValueId<Ctx>>| !#[trigger] r.emitted_outputs.items@.contains(o) by { assert(!r.emitted_outputs.has(o)); }
        assert forall|vals: Seq<(Ctx::Address, nat)>, q: Round| #[trigger] r.wf(vals, q) && r.sound(vals, q) by { assert(r.sound(vals, q)); }
    }
    r
}

/// A round has room made for two votes of each validator and for no more, however much voting power they have: Verus does not see memory, but no call that asks for more
/// is allowed. `set` cannot be made up: whoever calls has a validator set with as many validators. `stated.py` sees to it that the port asks for room nowhere else.
pub proof fn round_room<Ctx: Context>(expected: usize, set: Tracked<&Ctx::ValidatorSet>)
    ensures call_requires(PerRound::<Ctx>::with_expected_number_of_votes, (expected, set)) == (expected <= 2 * set@.vals().len()),
{
}

/// A vote is stored and counted. One that says something else than the stored vote of its validator is refused with both, and stored in its place only if it is certified.
pub fn round_add<Ctx: Context>(p: &mut PerRound<Ctx>, vote: SignedVote<Ctx>, weight: u64, certified: bool, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>) -> (r: Result<(), RecordVoteError<Ctx>>)
    requires old(p).wf(vals, vote.message.round), distinct(vals), total(vals) <= u64::MAX, vals.contains((vote.message.validator_address, weight as nat)),
    ensures ({
        let kv = old(p).received_votes@;
        let i = idx::<Ctx>(kv, vote.message.typ, vote.message.validator_address);
        let clash = i >= 0 && kv[i].message.value != vote.message.value;
        &&& p.wf(vals, vote.message.round) && p.received_votes@ == added::<Ctx>(kv, vote, certified)
        &&& p.emitted_outputs == old(p).emitted_outputs && p.polka_certificate == old(p).polka_certificate
        &&& r is Err == clash && (r matches Err(RecordVoteError::ConflictingVote { existing, conflicting }) ==> existing == kv[i] && conflicting == vote)
    }),
{
    p.add(vote, weight, certified, Ghost(vals))
}

pub fn round_proposals_new<Ctx: Context>() -> (r: RoundProposals<Ctx>)
    ensures r.proposals@.len() == 0,
{
    RoundProposals::default()
}

pub fn round_proposals_read<'a, Ctx: Context>(p: &'a RoundProposals<Ctx>) -> (r: &'a Vec<(SignedProposal<Ctx>, Validity)>)
    ensures *r == p.proposals,
{
    p.get_proposals_and_validities()
}

pub fn round_proposals_add<Ctx: Context>(p: &mut RoundProposals<Ctx>, x: SignedProposal<Ctx>, ok: Validity) -> (r: StoreProposalResult<Ctx>)
    requires old(p).proposals@.len() > 0 ==> old(p).proposals@[0].0.message.validator_address == x.message.validator_address,
    ensures p.proposals@ == stored::<Ctx>(old(p).proposals@, x, ok), r == stored_result::<Ctx>(old(p).proposals@, x, ok),
{
    p.add(x, ok)
}

// --- the round state ---

/// No timer is set.
pub open spec fn unset(t: ScheduledTimeouts) -> bool { !t.has(TimeoutKind::Propose) && !t.has(TimeoutKind::Prevote) && !t.has(TimeoutKind::Precommit) }

/// The timers are those of `a` and `k`, if a round has such a timer.
pub open spec fn set_too(a: ScheduledTimeouts, k: TimeoutKind, b: ScheduledTimeouts) -> bool {
    &&& b.has(TimeoutKind::Propose) == (a.has(TimeoutKind::Propose) || k is Propose)
    &&& b.has(TimeoutKind::Prevote) == (a.has(TimeoutKind::Prevote) || k is Prevote)
    &&& b.has(TimeoutKind::Precommit) == (a.has(TimeoutKind::Precommit) || k is Precommit)
}

/// A timer that a round has, and that is not set yet.
pub open spec fn is_new(a: ScheduledTimeouts, k: TimeoutKind) -> bool { (k is Propose || k is Prevote || k is Precommit) && !a.has(k) }

/// The timers: none at first, each set once, all cleared together.
pub fn timers<Ctx: Context>(t: &mut ScheduledTimeouts, k: TimeoutKind) -> (r: (ScheduledTimeouts, bool))
    ensures r.0.bits == 0, unset(r.0), r.1 == is_new(*old(t), k), set_too(*old(t), k, *t),
{
    (ScheduledTimeouts::default(), t.check(k))
}

pub fn timers_cleared(t: &mut ScheduledTimeouts)
    ensures t.bits == 0, unset(*t),
{
    t.clear()
}

/// A round state: at its beginning, and the same again.
pub fn state_new<Ctx: Context>(h: Ctx::Height, r: Round) -> (s: (RoundState<Ctx>, RoundState<Ctx>, RoundState<Ctx>))
    ensures
        s.0.height == h, s.0.round == r, s.0.step == Step::Unstarted, s.0.locked is None, s.0.valid is None, s.0.decision is None, unset(s.0.scheduled_timeouts), s.1 == s.0,
        s.2.round == Round::Nil, s.2.step == Step::Unstarted, s.2.locked is None, s.2.valid is None, s.2.decision is None, unset(s.2.scheduled_timeouts),
{
    let s = RoundState::new(h, r);
    let c = s.clone();
    (s, c, RoundState::default())
}

/// Each change of one field leaves the others as they are, but for a round, which begins without timers.
pub fn state_with<Ctx: Context>(s: RoundState<Ctx>, r: Round, k: Step) -> (o: (RoundState<Ctx>, RoundState<Ctx>))
    ensures
        o.0.round == r, unset(o.0.scheduled_timeouts), o.0.height == s.height, o.0.step == s.step, o.0.locked == s.locked, o.0.valid == s.valid, o.0.decision == s.decision,
        o.1.step == k, o.1.height == s.height, o.1.round == s.round, o.1.locked == s.locked, o.1.valid == s.valid, o.1.decision == s.decision, o.1.scheduled_timeouts == s.scheduled_timeouts,
{
    let c = s.clone();
    (s.with_round(r), c.with_step(k))
}

/// The lock, the valid value and the decision: the value is the one given, the round the state's own, and for the decision the one given.
pub fn state_sets<Ctx: Context>(s: RoundState<Ctx>, v: Ctx::Value, r: Round) -> (o: (RoundState<Ctx>, RoundState<Ctx>, RoundState<Ctx>))
    ensures
        o.0 == (RoundState::<Ctx> { locked: Some(RoundValue { value: v, round: s.round }), ..s }),
        o.1 == (RoundState::<Ctx> { valid: Some(RoundValue { value: v, round: s.round }), ..s }),
        o.2 == (RoundState::<Ctx> { decision: Some(RoundValue { value: v, round: r }), ..s }),
{
    let (a, b) = (s.clone(), s.clone());
    let (x, y) = (v.clone(), v.clone());
    (a.set_locked(x), b.set_valid(y), s.set_decision(r, v))
}

pub fn state_checks<Ctx: Context>(s: &mut RoundState<Ctx>, k: TimeoutKind) -> (b: bool)
    ensures b == is_new(old(s).scheduled_timeouts, k), set_too(old(s).scheduled_timeouts, k, s.scheduled_timeouts), *s == (RoundState::<Ctx> { scheduled_timeouts: s.scheduled_timeouts, ..*old(s) }),
{
    s.check_timeout(k)
}

pub fn state_updates<Ctx: Context>(s: &mut RoundState<Ctx>, r: Round)
    ensures s.round == r, unset(s.scheduled_timeouts), *s == (RoundState::<Ctx> { round: r, scheduled_timeouts: s.scheduled_timeouts, ..*old(s) }),
{
    s.update_round(r)
}

// --- the state machine ---

/// Whose turn it is.
pub fn info_of<'a, Ctx: Context>(at: Round, me: &'a Ctx::Address, who: &'a Ctx::Address) -> (r: ((Info<'a, Ctx>, Info<'a, Ctx>), (bool, bool)))
    ensures
        r.0.0.input_round == at, *r.0.0.address == *me, *r.0.0.proposer == *who, r.0.1.input_round == at, *r.0.1.address == *me, *r.0.1.proposer == *me,
        r.1.0 == (*me == *who), r.1.1,
{
    let (i, j) = (Info::new(at, me, who), Info::new_proposer(at, me));
    let r = (i.is_proposer(), j.is_proposer());
    ((i, j), r)
}

pub fn transitions<Ctx: Context>(s: RoundState<Ctx>, o: RoundOutput<Ctx>) -> (r: (Transition<Ctx>, Transition<Ctx>, Transition<Ctx>))
    ensures
        r.0.next_state == s, r.0.output is None, r.0.valid, r.1.next_state == s, r.1.output is None, !r.1.valid,
        r.2.next_state == s, r.2.output == Some(o), !r.2.valid,
{
    let (a, b) = (s.clone(), s.clone());
    (Transition::to(a), Transition::invalid(b), Transition::invalid(s).with_output(o))
}

/// Outputs, field by field.
pub fn outputs_made<Ctx: Context>(ctx: &Ctx, typ: VoteType, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address, k: TimeoutKind) -> (o: (RoundOutput<Ctx>, RoundOutput<Ctx>, RoundOutput<Ctx>))
    ensures
        o.0 == RoundOutput::<Ctx>::Vote(Vote { typ, height: h, round: r, value: id, validator_address: a, extension: None }),
        o.1 == RoundOutput::<Ctx>::ScheduleTimeout(Timeout { kind: k, round: r }), o.2 == RoundOutput::<Ctx>::GetValueAndScheduleTimeout(h, r, Timeout { kind: k, round: r }),
{
    let g = h.clone();
    let v = match typ { VoteType::Prevote => RoundOutput::prevote(ctx, h, r, id, a), VoteType::Precommit => RoundOutput::precommit(ctx, h, r, id, a) };
    (v, RoundOutput::schedule_timeout(r, k), RoundOutput::get_value_and_schedule_timeout(g, r, k))
}

pub fn outputs_of_values<Ctx: Context>(ctx: &Ctx, h: Ctx::Height, r: Round, v: Ctx::Value, pol_round: Round, a: Ctx::Address, p: Proposal<Ctx>) -> (o: (RoundOutput<Ctx>, RoundOutput<Ctx>))
    ensures o.0 == RoundOutput::<Ctx>::Proposal(Proposal { height: h, round: r, value: v, pol_round, validator_address: a }), o.1 == RoundOutput::<Ctx>::Decision(r, p),
{
    (RoundOutput::proposal(ctx, h, r, v, pol_round, a), RoundOutput::decision(r, p))
}

/// The transition applies, and leads to `s`, with the timers `tm` in place of its own and the output `o`.
pub open spec fn turns<Ctx: Context>(t: Transition<Ctx>, s: RoundState<Ctx>, tm: ISet<Clock>, o: Option<RoundOutput<Ctx>>) -> bool {
    &&& t.next_state == (RoundState::<Ctx> { scheduled_timeouts: t.next_state.scheduled_timeouts, ..s }) && t.valid && t.output == o
    &&& forall|c: Clock| #[trigger] timers_v(t.next_state.scheduled_timeouts).contains(c) == tm.contains(c)
}

/// The vote that a process `me` in the state `s` casts.
pub open spec fn votes_for_it<Ctx: Context>(s: RoundState<Ctx>, me: Ctx::Address, typ: VoteType, id: Option<ValueId<Ctx>>) -> Option<RoundOutput<Ctx>> {
    Some(RoundOutput::Vote(Vote { typ, height: s.height, round: s.round, value: match id { Some(x) => NilOrVal::Val(x), None => NilOrVal::Nil }, validator_address: me, extension: None }))
}

/// L22 to L25: the value, unless another one is locked. L28 to L31: the value too if the polka the proposal names is no older than the lock.
pub open spec fn prevotes_for<Ctx: Context>(s: RoundState<Ctx>, p: Proposal<Ctx>, names_polka: bool) -> Option<ValueId<Ctx>> {
    let id = p.value.spec_id();
    if s.locked is None || s.locked->Some_0.value.spec_id() == id || (names_polka && rv(s.locked->Some_0.round) <= rv(p.pol_round)) { Some(id) } else { None }
}

/// What the state machine does with the input `x`, given for round `at`, in the process `me` when `who` is the round's proposer: Algorithm 1, line by line, from any
/// state. An input that does not apply changes nothing, and the transition says that it did not.
pub open spec fn by_the_book<Ctx: Context>(s: RoundState<Ctx>, me: Ctx::Address, who: Ctx::Address, at: Round, x: RoundInput<Ctx>, t: Transition<Ctx>) -> bool {
    let tm = timers_v(s.scheduled_timeouts);
    let here = at == s.round;
    let timer = |k: TimeoutKind, r: Round| Some(RoundOutput::<Ctx>::ScheduleTimeout(Timeout { kind: k, round: r }));
    let now = |p: Proposal<Ctx>| Some(RoundValue { value: p.value, round: s.round });
    let earlier = |p: Proposal<Ctx>| 0 <= rv(p.pol_round) < rv(s.round);
    let ignored = {
        &&& t.next_state == (RoundState::<Ctx> { scheduled_timeouts: t.next_state.scheduled_timeouts, ..s }) && !t.valid && t.output is None
        &&& forall|c: Clock| #[trigger] timers_v(t.next_state.scheduled_timeouts).contains(c) == tm.contains(c)
    };
    let prevotes = |id: Option<ValueId<Ctx>>| turns::<Ctx>(t, RoundState { step: Step::Prevote, ..s }, tm, votes_for_it::<Ctx>(s, me, VoteType::Prevote, id));
    let precommits_nil = turns::<Ctx>(t, RoundState { step: Step::Precommit, ..s }, tm, votes_for_it::<Ctx>(s, me, VoteType::Precommit, None));
    let enters = |r: Round| turns::<Ctx>(t, RoundState { round: r, step: Step::Unstarted, ..s }, ISet::empty(), Some(RoundOutput::NewRound(r)));
    if s.step == Step::Commit { ignored } else {
        // L11 to L21
        &&& x matches RoundInput::NewRound(r) ==> if s.step != Step::Unstarted { ignored } else {
                let s1 = RoundState::<Ctx> { round: r, step: Step::Propose, ..s };
                if me != who { turns::<Ctx>(t, s1, iset![Clock::Propose], timer(TimeoutKind::Propose, r)) }
                else if let Some(v) = s.valid {
                    turns::<Ctx>(t, s1, ISet::empty(), Some(RoundOutput::Proposal(Proposal { height: s.height, round: r, value: v.value, pol_round: v.round, validator_address: me })))
                } else { turns::<Ctx>(t, s1, iset![Clock::Propose], Some(RoundOutput::GetValueAndScheduleTimeout(s.height, r, Timeout { kind: TimeoutKind::Propose, round: r }))) }
            }
        &&& x matches RoundInput::ProposeValue(v) ==> if here && s.step == Step::Propose {
                turns::<Ctx>(t, s, tm, Some(RoundOutput::Proposal(Proposal { height: s.height, round: s.round, value: v, pol_round: Round::Nil, validator_address: me })))
            } else { ignored }
        // L22 to L33, L57
        &&& x matches RoundInput::Proposal(p) ==> if here && s.step == Step::Propose && p.pol_round == Round::Nil { prevotes(prevotes_for::<Ctx>(s, p, false)) } else { ignored }
        &&& x matches RoundInput::ProposalAndPolkaPrevious(p) ==> if here && s.step == Step::Propose && earlier(p) { prevotes(prevotes_for::<Ctx>(s, p, true)) } else { ignored }
        &&& x matches RoundInput::InvalidProposalAndPolkaPrevious(p) ==> if here && s.step == Step::Propose && earlier(p) { prevotes(None) } else { ignored }
        &&& x is InvalidProposal || x is TimeoutPropose ==> if here && s.step == Step::Propose { prevotes(None) } else { ignored }
        // L34
        &&& x is PolkaAny ==> if here && s.step == Step::Prevote {
                turns::<Ctx>(t, s, tm.insert(Clock::Prevote), if tm.contains(Clock::Prevote) { None } else { timer(TimeoutKind::Prevote, s.round) })
            } else { ignored }
        // L36 to L43
        &&& x matches RoundInput::ProposalAndPolkaCurrent(p) ==> if here && s.step == Step::Prevote {
                turns::<Ctx>(t, RoundState { step: Step::Precommit, locked: now(p), valid: now(p), ..s }, tm, votes_for_it::<Ctx>(s, me, VoteType::Precommit, Some(p.value.spec_id())))
            } else if here && s.step == Step::Precommit { turns::<Ctx>(t, RoundState { valid: now(p), ..s }, tm, None) } else { ignored }
        // L44, L61
        &&& x is PolkaNil || x is TimeoutPrevote ==> if here && s.step == Step::Prevote { precommits_nil } else { ignored }
        // L47, L65
        &&& x is PrecommitAny ==> if here { turns::<Ctx>(t, s, tm.insert(Clock::Precommit), if tm.contains(Clock::Precommit) { None } else { timer(TimeoutKind::Precommit, s.round) }) } else { ignored }
        &&& x is TimeoutPrecommit ==> if here { enters(match s.round { Round::Nil => Round::Some(0), Round::Some(q) => Round::Some((q + 1) as u32) }) } else { ignored }
        // L55
        &&& x matches RoundInput::SkipRound(r) ==> if rv(r) > rv(s.round) { enters(r) } else { ignored }
        // L49 to L54, in any round. A state that has decided stays as it is
        &&& x matches RoundInput::ProposalAndPrecommitValue(p) ==> if let Some(d) = s.decision {
                &&& t.next_state == (RoundState::<Ctx> { scheduled_timeouts: t.next_state.scheduled_timeouts, ..s }) && t.output is None && t.valid == (d.value.spec_id() == p.value.spec_id())
                &&& forall|c: Clock| #[trigger] timers_v(t.next_state.scheduled_timeouts).contains(c) == tm.contains(c)
            } else { turns::<Ctx>(t, RoundState { step: Step::Commit, decision: Some(RoundValue { value: p.value, round: p.round }), ..s }, tm, Some(RoundOutput::Decision(s.round, p))) }
        &&& x is NoInput ==> ignored
    }
}

/// The state machine, in both of its forms.
pub fn machine_applies<Ctx: Context>(ctx: &Ctx, s: RoundState<Ctx>, me: &Ctx::Address, who: &Ctx::Address, at: Round, x: RoundInput<Ctx>, as_method: bool) -> (t: Transition<Ctx>)
    requires
        // where upstream asserts it or the round number would overflow
        x matches RoundInput::ProposalAndPolkaPrevious(p) ==> (s.step == Step::Propose && at == s.round && 0 <= rv(p.pol_round) < rv(s.round) ==> rv(p.pol_round) < rv(p.round)),
        x is TimeoutPrecommit && s.step != Step::Commit && at == s.round ==> s.round != Round::Some(0xffff_ffff),
    ensures by_the_book::<Ctx>(s, *me, *who, at, x, t),
{
    let info = Info::new(at, me, who);
    if as_method { s.apply(ctx, &info, x) } else { super::state_machine::state_machine::apply(ctx, s, &info, x) }
}

/// One line each, from any state: the callers above choose when. L11 to L21, L57 and L61.
pub fn lines_of_proposing<Ctx: Context>(ctx: &Ctx, s: RoundState<Ctx>, me: &Ctx::Address, v: Ctx::Value) -> (t: (Transition<Ctx>, Transition<Ctx>, Transition<Ctx>))
    requires unset(s.scheduled_timeouts),
    ensures ({
        let s1 = RoundState::<Ctx> { step: Step::Propose, ..s };
        let x = Timeout { kind: TimeoutKind::Propose, round: s.round };
        &&& if let Some(l) = s.valid { turns::<Ctx>(t.0, s1, ISet::empty(), Some(RoundOutput::Proposal(Proposal { height: s.height, round: s.round, value: l.value, pol_round: l.round, validator_address: *me }))) }
            else { turns::<Ctx>(t.0, s1, iset![Clock::Propose], Some(RoundOutput::GetValueAndScheduleTimeout(s.height, s.round, x))) }
        &&& turns::<Ctx>(t.1, s1, iset![Clock::Propose], Some(RoundOutput::ScheduleTimeout(x)))
        &&& turns::<Ctx>(t.2, s1, ISet::empty(), Some(RoundOutput::Proposal(Proposal { height: s.height, round: s.round, value: v, pol_round: Round::Nil, validator_address: *me })))
    }),
{
    proof { assert(timers_v(s.scheduled_timeouts) =~= ISet::empty()); no_timer_fixed(s.scheduled_timeouts); }
    let (a, b) = (s.clone(), s.clone());
    (propose_valid_or_get_value(ctx, a, me), schedule_timeout_propose(b), propose(ctx, s, v, me))
}

/// L22 to L33.
pub fn lines_of_prevoting<Ctx: Context>(ctx: &Ctx, s: RoundState<Ctx>, me: &Ctx::Address, p: &Proposal<Ctx>) -> (t: (Transition<Ctx>, Transition<Ctx>))
    requires p.pol_round == Round::Nil || rv(p.pol_round) < rv(p.round),
    ensures
        turns::<Ctx>(t.0, RoundState { step: Step::Prevote, ..s }, timers_v(s.scheduled_timeouts), votes_for_it::<Ctx>(s, *me, VoteType::Prevote, prevotes_for::<Ctx>(s, *p, p.pol_round != Round::Nil))),
        turns::<Ctx>(t.1, RoundState { step: Step::Prevote, ..s }, timers_v(s.scheduled_timeouts), votes_for_it::<Ctx>(s, *me, VoteType::Prevote, None)),
{
    let c = s.clone();
    let t = match p.pol_round { Round::Nil => prevote(ctx, s, me, p), _ => prevote_previous(ctx, s, me, p) };
    (t, prevote_nil(ctx, c, me))
}

/// L34 to L48.
pub fn lines_of_precommitting<Ctx: Context>(ctx: &Ctx, s: RoundState<Ctx>, me: &Ctx::Address, p: Proposal<Ctx>) -> (t: (Transition<Ctx>, Transition<Ctx>, Transition<Ctx>))
    ensures ({
        let tm = timers_v(s.scheduled_timeouts);
        let v = Some(RoundValue { value: p.value, round: s.round });
        // only a process that has not precommitted yet does so, and locks
        &&& if s.step == Step::Prevote { turns::<Ctx>(t.0, RoundState { step: Step::Precommit, locked: v, valid: v, ..s }, tm, votes_for_it::<Ctx>(s, *me, VoteType::Precommit, Some(p.value.spec_id()))) }
            else { turns::<Ctx>(t.0, s, tm, None) }
        &&& turns::<Ctx>(t.1, RoundState { step: Step::Precommit, ..s }, tm, votes_for_it::<Ctx>(s, *me, VoteType::Precommit, None))
        &&& turns::<Ctx>(t.2, RoundState { valid: v, ..s }, tm, None)
    }),
{
    let (a, b) = (s.clone(), s.clone());
    let v = set_valid_value(a, &p);
    (precommit(ctx, s, me, p), precommit_nil(ctx, b, me), v)
}

/// The two timers of L34 and L47, set once.
pub fn lines_of_waiting<Ctx: Context>(s: RoundState<Ctx>) -> (t: (Transition<Ctx>, Transition<Ctx>))
    ensures ({
        let tm = timers_v(s.scheduled_timeouts);
        let timer = |k: TimeoutKind| Some(RoundOutput::<Ctx>::ScheduleTimeout(Timeout { kind: k, round: s.round }));
        &&& turns::<Ctx>(t.0, s, tm.insert(Clock::Prevote), if tm.contains(Clock::Prevote) { None } else { timer(TimeoutKind::Prevote) })
        &&& turns::<Ctx>(t.1, s, tm.insert(Clock::Precommit), if tm.contains(Clock::Precommit) { None } else { timer(TimeoutKind::Precommit) })
    }),
{
    let a = s.clone();
    (schedule_timeout_prevote(a), schedule_timeout_precommit(s))
}

/// L49 to L56, L65: the next round, and the decision. A second decision is not made.
pub fn lines_of_leaving<Ctx: Context>(s: RoundState<Ctx>, r: Round, p: Proposal<Ctx>) -> (t: (Transition<Ctx>, Transition<Ctx>))
    ensures
        turns::<Ctx>(t.0, RoundState { round: r, step: Step::Unstarted, ..s }, ISet::empty(), Some(RoundOutput::NewRound(r))),
        if let Some(d) = s.decision { t.1.next_state == s && t.1.output is None && t.1.valid == (d.value.spec_id() == p.value.spec_id()) }
        else { turns::<Ctx>(t.1, RoundState { step: Step::Commit, decision: Some(RoundValue { value: p.value, round: p.round }), ..s }, timers_v(s.scheduled_timeouts), Some(RoundOutput::Decision(r, p))) },
{
    let a = s.clone();
    (round_skip(a, r), commit(s, r, p))
}

// --- the driver's calls about evidence, without a machine ---

pub fn driver_evidence<Ctx: Context>(d: &mut Driver<Ctx>, vote: SignedVote<Ctx>) -> (r: Option<DoubleVote<Ctx>>)
    requires old(d).wf(),
    ensures d.wf(), vote_compared::<Ctx>(*old(d), vote, *d, r),
{
    d.detect_vote_equivocation(vote)
}

pub fn driver_records<Ctx: Context>(d: &mut Driver<Ctx>, x: SignedProposal<Ctx>, y: SignedProposal<Ctx>) -> (r: bool)
    requires old(d).wf(),
    ensures d.wf(), proposals_recorded::<Ctx>(*old(d), x, y, *d, r),
{
    d.record_proposal_evidence(x, y)
}

pub fn driver_takes_votes<Ctx: Context>(d: &mut Driver<Ctx>) -> (r: VoteEvidenceMap<Ctx>)
    requires old(d).wf(),
    ensures d.wf(), vote_evidence_taken::<Ctx>(*old(d), *d, r),
{
    d.take_vote_evidence()
}

pub fn driver_takes_proposals<Ctx: Context>(d: &mut Driver<Ctx>) -> (r: ProposalEvidenceMap<Ctx>)
    requires old(d).wf(),
    ensures d.wf(), proposal_evidence_taken::<Ctx>(*old(d), *d, r),
{
    d.take_proposal_evidence()
}

// ---------------------------------------------------------------
// What the host brings
// ---------------------------------------------------------------

pub trait HostLeaf: Sized {
    fn clone(&self) -> (r: Self)
        ensures r == *self;

    fn eq(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other);
}

pub trait HostHeight: HostLeaf {
    spec fn below(&self, other: &Self) -> bool;

    fn zero() -> (r: Self);

    fn lt(&self, other: &Self) -> (b: bool)
        ensures b == self.below(other);
}

pub trait HostValue: HostLeaf {
    type Id: Leaf;

    spec fn spec_id(&self) -> Self::Id;

    fn id(&self) -> (r: Self::Id)
        ensures r == self.spec_id();
}

pub trait HostSet<A: Leaf>: HostLeaf {
    spec fn vals(&self) -> Seq<Validator<A>>;

    /// No address is there twice, and the voting power adds up to a `u64`.
    proof fn law(&self)
        ensures
            forall|i: int, j: int| 0 <= i < self.vals().len() && 0 <= j < self.vals().len() && self.vals()[i].address == self.vals()[j].address ==> i == j,
            total(powers(self.vals())) <= u64::MAX;

    fn count(&self) -> (r: usize)
        ensures r == self.vals().len(), 2 * r <= usize::MAX;

    fn total_voting_power(&self) -> (r: u64)
        ensures r == total(powers(self.vals()));

    fn get_by_address(&self, address: &A) -> (r: Option<&Validator<A>>)
        ensures
            r matches Some(v) ==> v.address == *address && exists|i: int| 0 <= i < self.vals().len() && #[trigger] self.vals()[i] == *v,
            r is None ==> forall|i: int| 0 <= i < self.vals().len() ==> (#[trigger] self.vals()[i]).address != *address;
}

pub trait HostContext: Sized {
    type Address: Leaf;
    type Height: Height;
    type Value: Value;
    type Extension: Leaf;
    type Signature: Leaf;
    type ValidatorSet: ValidatorSet<Self::Address>;
}

/// The traits ask no more than that.
struct As<T>(T);

impl<T: HostLeaf> Leaf for As<T> {
    fn clone(&self) -> (r: Self) { As(self.0.clone()) }

    fn eq(&self, other: &Self) -> (b: bool) { self.0.eq(&other.0) }
}

impl<T: HostHeight> Height for As<T> {
    closed spec fn below(&self, other: &Self) -> bool { self.0.below(&other.0) }

    fn zero() -> (r: Self) { As(T::zero()) }

    fn lt(&self, other: &Self) -> (b: bool) { self.0.lt(&other.0) }
}

impl<T: HostValue> Value for As<T> {
    type Id = T::Id;

    closed spec fn spec_id(&self) -> T::Id { self.0.spec_id() }

    fn id(&self) -> (r: T::Id) { self.0.id() }
}

impl<A: Leaf, T: HostSet<A>> ValidatorSet<A> for As<T> {
    closed spec fn vals(&self) -> Seq<Validator<A>> { self.0.vals() }

    proof fn law(&self) { self.0.law(); }

    fn count(&self) -> (r: usize) { self.0.count() }

    fn total_voting_power(&self) -> (r: u64) { self.0.total_voting_power() }

    fn get_by_address(&self, address: &A) -> (r: Option<&Validator<A>>) { self.0.get_by_address(address) }
}

impl<T: HostContext> Context for As<T> {
    type Address = T::Address;
    type Height = T::Height;
    type Value = T::Value;
    type Extension = T::Extension;
    type Signature = T::Signature;
    type ValidatorSet = T::ValidatorSet;
}

/// And no less.
struct Is<T>(T);

impl<T: Leaf> HostLeaf for Is<T> {
    fn clone(&self) -> (r: Self) { Is(self.0.clone()) }

    fn eq(&self, other: &Self) -> (b: bool) { self.0.eq(&other.0) }
}

impl<T: Height> HostHeight for Is<T> {
    closed spec fn below(&self, other: &Self) -> bool { self.0.below(&other.0) }

    fn zero() -> (r: Self) { Is(T::zero()) }

    fn lt(&self, other: &Self) -> (b: bool) { self.0.lt(&other.0) }
}

impl<T: Value> HostValue for Is<T> {
    type Id = T::Id;

    closed spec fn spec_id(&self) -> T::Id { self.0.spec_id() }

    fn id(&self) -> (r: T::Id) { self.0.id() }
}

impl<A: Leaf, T: ValidatorSet<A>> HostSet<A> for Is<T> {
    closed spec fn vals(&self) -> Seq<Validator<A>> { self.0.vals() }

    proof fn law(&self) { self.0.law(); }

    fn count(&self) -> (r: usize) { self.0.count() }

    fn total_voting_power(&self) -> (r: u64) { self.0.total_voting_power() }

    fn get_by_address(&self, address: &A) -> (r: Option<&Validator<A>>) {
        let r = self.0.get_by_address(address);
        proof { if let Some(v) = r { let i = choose|i: int| 0 <= i < self.0.vals().len() && self.0.vals()[i] == *v; assert(self.vals()[i] == *v); } }
        r
    }
}

impl<T: Context> HostContext for Is<T> {
    type Address = T::Address;
    type Height = T::Height;
    type Value = T::Value;
    type Extension = T::Extension;
    type Signature = T::Signature;
    type ValidatorSet = T::ValidatorSet;
}

// ---------------------------------------------------------------
// A host exists
// ---------------------------------------------------------------

impl Leaf for u64 {
    fn clone(&self) -> (r: Self) { *self }

    fn eq(&self, other: &Self) -> (b: bool) { *self == *other }
}

impl Height for u64 {
    open spec fn below(&self, other: &Self) -> bool { *self < *other }

    fn zero() -> (r: Self) { 0 }

    fn lt(&self, other: &Self) -> (b: bool) { *self < *other }
}

impl Value for u64 {
    type Id = u64;

    open spec fn spec_id(&self) -> u64 { *self }

    fn id(&self) -> (r: u64) { *self }
}

/// Validators in a list. A list that breaks the rules of a validator set stands for the empty set.
pub enum Table {
    End,
    More(Validator<u64>, Box<Table>),
}

pub open spec fn lawful(v: Seq<Validator<u64>>) -> bool {
    &&& v.len() <= 1000 && total(powers(v)) <= u64::MAX
    &&& forall|i: int, j: int| 0 <= i < v.len() && 0 <= j < v.len() && v[i].address == v[j].address ==> i == j
}

impl Table {
    pub open spec fn list(&self) -> Seq<Validator<u64>>
        decreases *self,
    {
        match self { Table::End => Seq::empty(), Table::More(v, rest) => rest.list().push(*v) }
    }

    fn find(&self, address: u64) -> (r: Option<&Validator<u64>>)
        ensures
            r matches Some(v) ==> v.address == address && self.list().contains(*v),
            r is None ==> forall|i: int| 0 <= i < self.list().len() ==> (#[trigger] self.list()[i]).address != address,
        decreases *self,
    {
        match self {
            Table::End => None,
            Table::More(v, rest) => {
                proof { assert(self.list().last() == *v); assert(self.list().drop_last() =~= rest.list()); }
                if v.address == address { return Some(v); }
                let r = rest.find(address);
                proof {
                    if let Some(x) = r {
                        let i = choose|i: int| 0 <= i < rest.list().len() && rest.list()[i] == *x;
                        assert(self.list()[i] == *x);
                    } else {
                        assert forall|i: int| 0 <= i < self.list().len() implies (#[trigger] self.list()[i]).address != address by {
                            if i < rest.list().len() { assert(self.list()[i] == rest.list()[i]); }
                        }
                    }
                }
                r
            },
        }
    }

    /// How many there are and what they add up to, if the list keeps the rules.
    fn check(&self) -> (r: Option<(usize, u64)>)
        ensures r is Some == lawful(self.list()), r matches Some(n) ==> n.0 == self.list().len() && n.1 == total(powers(self.list())),
        decreases *self,
    {
        match self {
            Table::End => Some((0, 0)),
            Table::More(v, rest) => {
                let r = rest.check();
                let twice = rest.find(v.address);
                proof {
                    let (all, some) = (self.list(), rest.list());
                    assert(all.drop_last() =~= some && all.last() == *v);
                    assert(powers(all).drop_last() =~= powers(some) && powers(all).last() == (v.address, v.voting_power as nat));
                    if lawful(all) {
                        assert forall|i: int, j: int| 0 <= i < some.len() && 0 <= j < some.len() && some[i].address == some[j].address implies i == j by {
                            assert(all[i] == some[i] && all[j] == some[j]);
                        }
                        assert(lawful(some));
                        if let Some(x) = twice {
                            let i = choose|i: int| 0 <= i < some.len() && some[i] == *x;
                            assert(all[i].address == all[all.len() - 1].address);
                        }
                    }
                    if lawful(some) && twice is None {
                        assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all.len() && all[i].address == all[j].address implies i == j by {
                            if i < some.len() { assert(all[i] == some[i]); }
                            if j < some.len() { assert(all[j] == some[j]); }
                        }
                    }
                }
                let (n, sum) = match r { Some(x) => x, None => { return None; } };
                if n >= 1000 || twice.is_some() { return None; }
                match sum.checked_add(v.voting_power) { Some(s) => Some((n + 1, s)), None => None }
            },
        }
    }
}

impl Leaf for Table {
    fn clone(&self) -> (r: Self)
        decreases *self,
    {
        match self {
            Table::End => Table::End,
            Table::More(v, rest) => {
                let more = Leaf::clone(&**rest);
                Table::More(Validator { address: v.address, voting_power: v.voting_power }, Box::new(more))
            },
        }
    }

    fn eq(&self, other: &Self) -> (b: bool)
        decreases *self,
    {
        match (self, other) {
            (Table::End, Table::End) => true,
            (Table::More(v, a), Table::More(w, b)) => v.address == w.address && v.voting_power == w.voting_power && Leaf::eq(&**a, &**b),
            _ => false,
        }
    }
}

impl ValidatorSet<u64> for Table {
    open spec fn vals(&self) -> Seq<Validator<u64>> { if lawful(self.list()) { self.list() } else { Seq::empty() } }

    proof fn law(&self) {}

    fn count(&self) -> (r: usize) { match self.check() { Some(x) => x.0, None => 0 } }

    fn total_voting_power(&self) -> (r: u64) { match self.check() { Some(x) => x.1, None => 0 } }

    fn get_by_address(&self, address: &u64) -> (r: Option<&Validator<u64>>) { if self.check().is_some() { self.find(*address) } else { None } }
}

/// Numbers for addresses, heights, values and signatures.
pub struct Plain;

impl Context for Plain {
    type Address = u64;
    type Height = u64;
    type Value = u64;
    type Extension = u64;
    type Signature = u64;
    type ValidatorSet = Table;
}

// ---------------------------------------------------------------
// The theorem's premises can be met, by running code
// ---------------------------------------------------------------

/// Every premise of the theorem holds of a machine that has all the voting power and took no message in, whenever its calls were made.
proof fn lemma_alone(m: Machine<Plain>, set: Table, address: u64, height: u64, leads: spec_fn(int) -> u64)
    requires
        lawful(set.list()), powers(set.vals()).len() == 1, powers(set.vals())[0].0 == address, total(powers(set.vals())) > 0,
        m.ok(), m.driver.me() == (Me::<Sh<Plain>> { addr: address, height, vals: powers(set.vals()), proposer: leads }),
        forall|x: int| 0 <= x < m.run@.calls.len() ==> (#[trigger] took_at::<Plain>(m, x)).len() == 0,
    ensures votes_once::<Plain>(m), announced::<Plain>(m), never_loses::<Plain>(m), shows_only_given::<Plain>(m),
{
    let vals = powers(set.vals());
    let y = Sys::<Sh<Plain>> { procs: seq![address], vals, height, proposer: leads };
    let ms = seq![m];
    let clock = Seq::new(m.run@.calls.len(), |x: int| x);
    let (ts, te) = (seq![clock], seq![clock]);
    reveal_with_fuel(t::power, 3);
    assert(plays::<Plain>(y, 0, m));
    assert(one_at_a_time::<Plain>(ms, ts, te));
    assert(delivered::<Plain>(y, ms, ts, te));
    assert(power(vals, faulty::<Sh<Plain>>(y)) == 0) by { assert(y.procs[0] == address); assert(y.procs.contains(address)); }
    let _ = theorem_exec_malachite::<Plain>(y, ms, ts, te);
    assert(ms[0] == m);
}

/// A set of one validator: the voting power is its own.
proof fn lemma_single(set: Table, address: u64, voting_power: u64)
    requires set == Table::More(Validator { address, voting_power }, Box::new(Table::End)), voting_power > 0,
    ensures
        lawful(set.list()), set.vals() == set.list(), set.vals().len() == 1, powers(set.vals()).len() == 1, powers(set.vals())[0].0 == address,
        total(powers(set.vals())) == voting_power, member(powers(set.vals()), address),
{
    reveal_with_fuel(Table::list, 3);
    reveal_with_fuel(t::power, 3);
    let one = Seq::<Validator<u64>>::empty().push(Validator { address, voting_power });
    assert(set.list() == one);
    assert(powers(one).drop_last() =~= Seq::<(u64, nat)>::empty());
    assert(powers(one)[0] == (address, voting_power as nat));
    assert(total(powers(one)) == voting_power);
}

/// A call that does not fail: the round's proposer is a validator, and the input is not refused.
fn one_call(m: &mut Machine<Plain>, msg: Input<Plain>) -> (r: Vec<Output<Plain>>)
    requires
        old(m).ok(), host_ok::<Plain>(old(m).driver, msg), refusal::<Plain>(old(m).driver, msg) is None,
        match msg { Input::NewRound(_, _, p) => member(old(m).driver.me().vals, p), _ => old(m).driver.live() },
    ensures
        m.ok(), m.driver.live(), m.driver.me() == old(m).driver.me(), m.gave@@ == old(m).gave@@ + r@,
        m.run@.calls == old(m).run@.calls.push(Call::Process(msg, Ok(r))), m.run@.at == old(m).run@.at.push(m.driver),
{
    match m.process(msg) { Ok(v) => v, Err(_) => { proof { assert(false); } Vec::new() } }
}

/// One validator with all the voting power begins its height, is told to start the round, and its timer for the proposal
/// elapses. The theorem holds of that run, and of what the two calls returned.
pub fn one_validator(address: u64, voting_power: u64, height: u64) -> (r: (Machine<Plain>, Vec<Output<Plain>>, Vec<Output<Plain>>))
    requires voting_power > 0,
    ensures r.0.ok(), r.0.run@.calls.len() >= 1, r.0.gave@@ == r.1@ + r.2@, votes_once::<Plain>(r.0), announced::<Plain>(r.0), never_loses::<Plain>(r.0), shows_only_given::<Plain>(r.0),
{
    hide(did);
    let set = Table::More(Validator { address, voting_power }, Box::new(Table::End));
    let ghost those = set;
    let ghost leads = |r: int| address;
    let ghost vals = powers(set.vals());
    proof { lemma_single(set, address, voting_power); }
    let mut m = Machine::<Plain>::new(Plain, height, set, address, ThresholdParams::default(), Ghost(leads));
    let ghost m0 = m;
    proof { assert(m.driver.st().round == 0 && m.driver.st().step is Unstarted); }
    let a = one_call(&mut m, Input::NewRound(height, Round::Some(0), address));
    let ghost m1 = m;
    proof { assert(m1.run@.calls =~= m0.run@.calls.push(m1.run@.calls[0])); assert(m1.gave@@ =~= a@); }
    // a host ends a height that comes to its last round
    let b = if m.driver.round().as_i64() < u32::MAX as i64 {
        one_call(&mut m, Input::TimeoutElapsed(Timeout { kind: TimeoutKind::Propose, round: Round::Some(0) }))
    } else { Vec::new() };
    proof {
        let n = m.run@.calls.len();
        assert(m1.run@.calls.len() == 1);
        if n == 2 { assert(m.run@.calls =~= m1.run@.calls.push(m.run@.calls[1])); }
        assert(m.gave@@ =~= a@ + b@);
        assert forall|x: int| 0 <= x < n implies (#[trigger] took_at::<Plain>(m, x)).len() == 0 by { if x == 0 { assert(m.run@.calls[0] == m1.run@.calls[0]); } }
        lemma_alone(m, those, address, height, leads);
    }
    (m, a, b)
}

} // verus!
