"""Wrong ports that four reviews of the case tried: the code, its internal contracts and lemmas, and the definitions they use are changed
together, so that only what is published can tell. Verus must reject every one, but for those with "gate": what is wrong with these is nothing
that Verus sees, and stated.py, which check.sh runs, must refuse them. The form is that of controls.py; "whole" for all others."""

P = "ports/malachite/"
TY = P + "types.rs"
D = P + "driver/driver.rs"
MUX = P + "driver/mux.rs"
PK = P + "driver/proposal_keeper.rs"
MO = P + "driver/model.rs"
TK = P + "driver/takes.rs"
CL = P + "driver/claims.rs"
VK = P + "votekeeper/keeper.rs"
EV = P + "votekeeper/evidence.rs"
SM = P + "state_machine/state_machine.rs"
ST = P + "state_machine/state.rs"
CO = P + "driver/coupling.rs"
AR = P + "driver/arrivals.rs"
OU = P + "driver/output.rs"
CT = P + "votekeeper/count.rs"
RV = P + "votekeeper/round_votes.rs"
SE = P + "driver/settled.rs"
GL = P + "driver/glue.rs"
TA = P + "votekeeper/tally.rs"
PR = P + "driver/prompt.rs"
SH = P + "shown.rs"
MA = P + "machine.rs"

WRONG_PORTS = [
    # clause 6: every peer that checks the signatures refuses the certificate the validator shows for its round
    ("wrong port: a round certificate made of votes puts the first vote's signature beside every address", [
        (TY, "            r.certificate.round_signatures@ == votes@.map_values(|v: SignedVote<Ctx>| round_sig::<Ctx>(v)),\n",
         """            r.certificate.round_signatures@.len() == votes@.len(),
            forall|i: int| 0 <= i < votes@.len() ==> of_vote::<Ctx>(#[trigger] r.certificate.round_signatures@[i], votes@[i]),
"""),
        (TY, """            r.round_signatures@ == votes@.map_values(|v: SignedVote<Ctx>| round_sig::<Ctx>(v)),
    {
        let ghost f = |v: SignedVote<Ctx>| round_sig::<Ctx>(v);
""",
         """            r.round_signatures@.len() == votes@.len(),
            forall|i: int| 0 <= i < votes@.len() ==> of_vote::<Ctx>(#[trigger] r.round_signatures@[i], votes@[i]),
    {
"""),
        (TY, "            invariant 0 <= i <= votes@.len(), f == (|v: SignedVote<Ctx>| round_sig::<Ctx>(v)), sigs@ == votes@.take(i as int).map_values(f),\n",
         "            invariant 0 <= i <= votes@.len(), sigs@.len() == i, forall|j: int| 0 <= j < i ==> of_vote::<Ctx>(#[trigger] sigs@[j], votes@[j]),\n"),
        (TY, """v.message.validator_address().clone(), v.signature.clone()));
            i += 1;
            assert(sigs@ =~= votes@.take(i as int).map_values(f));
        }
        assert(votes@.take(i as int) =~= votes@);
""",
         """v.message.validator_address().clone(), votes[0].signature.clone()));
            i += 1;
        }
"""),
        (TY, "impl<Ctx: Context> EnterRoundCertificate<Ctx> {\n",
         """/// The entry is of this vote.
pub open spec fn of_vote<Ctx: Context>(g: RoundSignature<Ctx>, v: SignedVote<Ctx>) -> bool {
    g.vote_type == v.message.typ && g.value_id == v.message.value && g.address == v.message.validator_address
}

impl<Ctx: Context> EnterRoundCertificate<Ctx> {
"""),
        (D, "    &&& x.certificate.round_signatures@ == votes.map_values(|v: SignedVote<Ctx>| round_sig::<Ctx>(v))\n",
         """    &&& x.certificate.round_signatures@.len() == votes.len()
    &&& forall|i: int| 0 <= i < votes.len() ==> of_vote::<Ctx>(#[trigger] x.certificate.round_signatures@[i], votes[i])
"""),
        (D, "        assert(x.round_signatures@[i] == round_sig::<Ctx>(v));\n",
         "        assert(of_vote::<Ctx>(x.round_signatures@[i], v));\n"),
    ], "whole"),
    # clause 6: the certificate lists a validator twice when its votes did not arrive side by side, and peers refuse a certificate with a repeated signer
    ("wrong port: the certificate for a skipped round leaves out a validator's second vote only when it came right after the first (`dedup_by_key`)", [
        (D, "        if seen::<Ctx>(kv.drop_last())(kv.last().message.validator_address) { d } else { d.push(kv.last()) }\n",
         "        if kv.len() > 1 && kv[kv.len() - 2].message.validator_address == kv.last().message.validator_address { d } else { d.push(kv.last()) }\n"),
        (D, """            } else {
                assert(e[d.len() as int].message.validator_address == a);
            }
""",
         """            } else {
                if k.len() > 0 { assert(k[k.len() - 1].message.validator_address != a); }
                assert(e[d.len() as int].message.validator_address == a);
            }
"""),
        (D, "        let mut seen_addresses: super::super::map::VecSet<Ctx::Address> = super::super::map::VecSet::new();\n",
         ""),
        (D, """                0 <= i <= received@.len(), received@ == kv, skip_votes@ == first_each::<Ctx>(kv.take(i as int)),
                forall|a: Ctx::Address| #[trigger] seen_addresses.has(a) == seen::<Ctx>(kv.take(i as int))(a),
""",
         "                0 <= i <= received@.len(), received@ == kv, skip_votes@ == first_each::<Ctx>(kv.take(i as int)),\n"),
        (D, """            let ghost k = kv.take(i as int);
            let ghost k1 = kv.take(i + 1);
            let ghost a0 = kv[i as int].message.validator_address;
            proof {
                assert(k1.drop_last() =~= k);
                assert(k1.last() == kv[i as int]);
                assert(seen_addresses.has(a0) == seen::<Ctx>(k)(a0));
            }
            if seen_addresses.insert(received[i].message.validator_address().clone()) { skip_votes.push(received[i].clone()); }
            i += 1;
            proof {
                assert forall|a: Ctx::Address| #[trigger] seen_addresses.has(a) == seen::<Ctx>(k1)(a) by {
                    if seen::<Ctx>(k)(a) {
                        let j = choose|j: int| 0 <= j < k.len() && (#[trigger] k[j]).message.validator_address == a;
                        assert(k1[j].message.validator_address == a);
                    }
                    if a == a0 { assert(k1[k1.len() - 1].message.validator_address == a); }
                    if seen::<Ctx>(k1)(a) {
                        let j = choose|j: int| 0 <= j < k1.len() && (#[trigger] k1[j]).message.validator_address == a;
                        if j < k.len() { assert(k[j].message.validator_address == a); }
                    }
                }
            }
""",
         """            let ghost k = kv.take(i as int);
            let ghost k1 = kv.take(i + 1);
            proof {
                assert(k1.drop_last() =~= k);
                assert(k1.last() == kv[i as int]);
                if i > 0 { assert(k1[k1.len() - 2] == kv[i - 1]); }
            }
            let again = i > 0 && received[i - 1].message.validator_address().eq(received[i].message.validator_address());
            if !again { skip_votes.push(received[i].clone()); }
            i += 1;
"""),
    ], "whole"),
    # clause 6: the certificate shown for the value names prevoters who never prevoted it; their signatures do not check and peers refuse it
    ("wrong port: the polka certificate kept for a value also takes the signatures of the validators that prevoted nil", [
        (TY, "    |v: SignedVote<Ctx>| v.message.typ == k && v.message.height == h && v.message.round == r && v.message.value == id\n",
         "    |v: SignedVote<Ctx>| v.message.typ == k && v.message.height == h && v.message.round == r && (v.message.value == id || v.message.value == NilOrVal::<ValueId<Ctx>>::Nil)\n"),
        (TY, "NilOrVal::Val(id) => id.eq(&value_id), NilOrVal::Nil => false };",
         "NilOrVal::Val(id) => id.eq(&value_id), NilOrVal::Nil => true };"),
        (VK, """                let prevotes = filter_votes::<Ctx>(&per_round.received_votes, VoteType::Prevote, &value);
                proof {
                    lemma_filter_twice(kv2, votes_for::<Ctx>(VoteType::Prevote, value),
                        super::super::types::says::<Ctx>(VoteType::Prevote, vote.message.height, vote.message.round, value));
                }
""",
         "                let prevotes = clone_vec::<SignedVote<Ctx>>(&per_round.received_votes);\n"),
    ], "whole"),
    # clause 6: `polka_certificate(round, value)` answers None although the validator has just been given that very certificate, so it cannot justify a proposal of the value again
    ("wrong port: after a polka certificate from a peer is taken in, the certificate kept for that round is dropped", [
        (VK, """    /// Return the commit certificate for the given round and value, if one has
    /// been recorded.
""",
         """    /// Forget the polka certificate of a round.
    pub fn clear_polka_certificate(&mut self, round: Round)
        requires old(self).wf(),
        ensures
            self.wf(), self.validator_set == old(self).validator_set, self.threshold_params == old(self).threshold_params,
            self.commit_certificates == old(self).commit_certificates, self.evidence == old(self).evidence,
            forall|q: Round| #[trigger] self.kv(q) == old(self).kv(q),
            forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] self.said(q, o) == old(self).said(q, o),
    {
        if let Some(p) = self.per_round.remove(&round) {
            let ghost p0 = p;
            let mut p = p;
            p.polka_certificate = None;
            assert(p.wf(self.vals(), round));
            self.per_round.insert(round, p);
            proof {
                assert forall|q: Round| #[trigger] self.kv(q) == old(self).kv(q) by { if q != round { assert(self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); } }
                assert forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] self.said(q, o) == old(self).said(q, o) by { if q != round { assert(self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); } }
            }
        } else {
            proof {
                assert forall|q: Round| #[trigger] self.kv(q) == old(self).kv(q) by { assert(self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); }
                assert forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] self.said(q, o) == old(self).said(q, o) by { assert(self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); }
            }
        }
    }

    /// Return the commit certificate for the given round and value, if one has
    /// been recorded.
"""),
        (MUX, """                lemma_vote_grown::<Ctx>(k, self.vote_keeper, signed_vote, this_round, true, out);
                lemma_grown_trans::<Ctx>(vk0, k, self.vote_keeper, VoteType::Prevote, r, id);
                lemma_poured_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
                lemma_told_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
            }
            i += 1;
        }
        assert(vs.take(i as int) =~= vs);
""",
         """                lemma_vote_grown::<Ctx>(k, self.vote_keeper, signed_vote, this_round, true, out);
                lemma_grown_trans::<Ctx>(vk0, k, self.vote_keeper, VoteType::Prevote, r, id);
                lemma_poured_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
                lemma_told_step::<Ctx>(vk0, k, self.vote_keeper, r, vs, i as int, this_round, out);
            }
            i += 1;
        }
        assert(vs.take(i as int) =~= vs);
        let ghost k = self.vote_keeper;
        self.vote_keeper.clear_polka_certificate(certificate.round);
        proof { lemma_grown_store::<Ctx>(vk0, k, self.vote_keeper, VoteType::Prevote, r, id); }
"""),
        (MUX, "    requires grown::<Ctx>(vk0, k, j, r, id, true), k1.per_round == k.per_round, k1.validator_set == k.validator_set,\n",
         """    requires grown::<Ctx>(vk0, k, j, r, id, true), k1.validator_set == k.validator_set, forall|q: Round| #[trigger] k1.kv(q) == k.kv(q),
        forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] k1.said(q, o) == k.said(q, o),
"""),
    ], "whole"),
    # clause 6: a host that asks `is_empty()` before it reports finds no evidence, and a lone equivocator is never reported
    ("wrong port: `EvidenceMap::is_empty` answers true when one validator equivocated", [
        (EV, """        ensures b == (self.accused().len() == 0),
    { self.map.entries.len() == 0 }""",
         """        ensures self.accused().len() == 0 ==> b,
    { self.map.entries.len() <= 1 }"""),
        (PK, """        ensures b == (self.accused().len() == 0),
    { self.map.entries.len() == 0 }""",
         """        ensures self.accused().len() == 0 ==> b,
    { self.map.entries.len() <= 1 }"""),
    ], "whole"),
    # clause 6: with vote extensions on, the round certificate made of a commit certificate has signatures that do not check, and peers refuse it
    ("wrong port: trimming a commit certificate keeps the signature of the vote extension in place of the vote's", [
        (TY, "    &&& r.commit_signatures@ == c.commit_signatures@.map_values(|s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: s.signature }",
         "    &&& r.commit_signatures@ == c.commit_signatures@.map_values(|s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: match s.extension { Some(e) => e.signature, None => s.signature } }"),
        (TY, "        let ghost f = |s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: s.signature }",
         "        let ghost f = |s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: match s.extension { Some(e) => e.signature, None => s.signature } }"),
        (TY, "                f == (|s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: s.signature }",
         "                f == (|s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: match s.extension { Some(e) => e.signature, None => s.signature } }"),
        (TY, "            sigs.push(CommitSignature::new(s.address.clone(), s.signature.clone()));",
         """            let signature = match s.extension.as_ref() { Some(e) => e.signature.clone(), None => s.signature.clone() };
            sigs.push(CommitSignature::new(s.address.clone(), signature));"""),
        (CL, """vote_type: VoteType::Precommit, value_id: NilOrVal::Val(x.value_id), address: s.address, signature: s.signature })
}

/// The signatures a round certificate keeps of a polka""",
         """vote_type: VoteType::Precommit, value_id: NilOrVal::Val(x.value_id), address: s.address, signature: match s.extension { Some(e) => e.signature, None => s.signature } })
}

/// The signatures a round certificate keeps of a polka"""),
    ], "whole"),
    # clause 6: at the new height `polka_certificate` hands out a certificate of the old height, and the one of this height is never kept
    ("wrong port: another height begins with the polka certificates of the last one", [
        (D, """        let vote_keeper = VoteKeeper::new(validator_set, self.threshold_params);
        self.vote_keeper = vote_keeper;
""",
         "        self.vote_keeper.reset(validator_set, self.threshold_params);\n"),
        (VK, "    /// Return the total weight (ie. voting power) of the network.\n",
         """    /// Reset for another height, with the rounds that are already allocated.
    pub fn reset(&mut self, validator_set: Ctx::ValidatorSet, threshold_params: ThresholdParams)
        requires standard(threshold_params),
        ensures
            self.wf(), self.validator_set == validator_set, self.threshold_params == threshold_params,
            forall|q: Round| #[trigger] self.kv(q) == Seq::<SignedVote<Ctx>>::empty(),
            forall|q: Round, o: Output<ValueId<Ctx>>| !#[trigger] self.said(q, o),
            forall|q: Round| (#[trigger] self.commit_certificates.spec_get(q)) is None,
            forall|a: Ctx::Address| #[trigger] self.evidence.pairs(a) == Seq::<DoubleVote<Ctx>>::empty(),
    {
        let mut rounds = replace(&mut self.per_round, VecMap::new()).entries;
        self.validator_set = validator_set;
        self.threshold_params = threshold_params;
        self.commit_certificates = VecMap::new();
        self.evidence = EvidenceMap::new();
        while rounds.len() > 0
            invariant
                self.wf(), self.validator_set == validator_set, self.threshold_params == threshold_params,
                forall|q: Round| (#[trigger] self.per_round.spec_get(q)) matches Some(p) ==> p.received_votes@ == Seq::<SignedVote<Ctx>>::empty() && forall|o: Output<ValueId<Ctx>>| !#[trigger] p.emitted_outputs.has(o),
                forall|q: Round| (#[trigger] self.commit_certificates.spec_get(q)) is None,
                forall|a: Ctx::Address| #[trigger] self.evidence.pairs(a) == Seq::<DoubleVote<Ctx>>::empty(),
            decreases rounds@.len(),
        {
            if let Some((round, per_round)) = rounds.pop() {
                let mut fresh: PerRound<Ctx> = PerRound::with_expected_number_of_votes(0, Tracked(&self.validator_set));
                assert(fresh.wf(self.vals(), round));
                fresh.polka_certificate = per_round.polka_certificate;
                assert(fresh.wf(self.vals(), round));
                self.per_round.insert(round, fresh);
            }
        }
    }

    /// Return the total weight (ie. voting power) of the network.
"""),
    ], "whole"),
    # clause 1a: a host that commits what `decided_value()` names commits a value that no quorum precommitted, and may see another one later
    ("wrong port: `decided_value()` answers with the valid value while nothing is decided", [
        (D, "        ensures r == (match self.round_state.decision { Some(d) => Some((d.round, d.value)), None => None }),",
         "        ensures r == (match self.round_state.decision { Some(d) => Some((d.round, d.value)), None => match self.round_state.valid { Some(v) => Some((v.round, v.value)), None => None } }),"),
        (D, """            Some(decision) => Some((decision.round, decision.value.clone())),
            None => None,""",
         """            Some(decision) => Some((decision.round, decision.value.clone())),
            None => match self.round_state.valid.as_ref() { Some(v) => Some((v.round, v.value.clone())), None => None },"""),
    ], "whole"),
    # clause 1a: the same height is decided a second time, perhaps with another value
    ("wrong port: a decided validator that sees votes of a later round enters it and forgets its decision", [
        (SM, "    if s.step == Step::Commit { ignored } else {\n",
         """    if s.step == Step::Commit {
        match input {
            Input::SkipRound(r) if rv(s.round) < rv(r) => Next::<Ctx> { s: State { step: Step::Unstarted, round: r, decision: None, ..s }, timers: ISet::empty(), out: Some(Output::NewRound(r)), valid: true },
            _ => ignored,
        }
    } else {
"""),
        (SM, "        (Step::Commit, _) => Transition::invalid(state),\n",
         """        (Step::Commit, Input::SkipRound(round)) if state.round.lt(&round) => {
            state.decision = None;
            round_skip(state, round)
        }
        (Step::Commit, _) => Transition::invalid(state),
"""),
        (SM, "        &&& s.decision is Some ==> n.decision == s.decision\n",
         ""),
        (SM, "        &&& n.decision != s.decision ==> input is ProposalAndPrecommitValue\n",
         ""),
    ], "whole"),
    # clause 1b: a validator that precommitted one value prevotes another with no later polka for it
    ("wrong port: a fresh proposal is compared with the valid value, not with the lock (L23)", [
        (SM, """    match s.locked {
        Some(l) => if l.value.spec_id() == p.value.spec_id()""",
         """    match s.valid {
        Some(l) => if l.value.spec_id() == p.value.spec_id()"""),
        (SM, """    let value = match &state.locked {
        Some(locked) if locked.value.id().eq(&proposed) => {
            // already locked on value
""",
         """    let value = match &state.valid {
        Some(locked) if locked.value.id().eq(&proposed) => {
            // already locked on value
"""),
    ], "whole"),
    # clause 1b: a validator that precommitted nil at the timeout precommits a value in the same round, which is an equivocation it is punished for
    ("wrong port: a polka that comes after the precommit makes the validator precommit its value too (L42)", [
        (SM, "                Next { s: State { valid: val(p), ..s }, timers: tm, out: None, valid: true }\n",
         "                Next { s: State { valid: val(p), ..s }, timers: tm, out: vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Val(p.value.spec_id())), valid: true }\n"),
        (SM, "            set_valid_value(state, &proposal)\n",
         """            let output = Output::precommit(ctx, state.height.clone(), state.round, NilOrVal::Val(proposal.value().id()), info.address.clone());
            set_valid_value(state, &proposal).with_output(output)
"""),
    ], "whole"),
    # clause 1c: a validator decides a value that nobody precommitted, while the others decide another in a later round
    ("wrong port: a valid proposal is decided once two thirds have precommitted anything in its round (L49)", [
        (MO, "reached::<Ctx>(vk, p.round, VoteType::Precommit, NilOrVal::Val(id))) {\n",
         "reached_any::<Ctx>(vk, p.round, VoteType::Precommit)) {\n"),
        (MUX, """VoteType::Precommit, Threshold::Value(proposal.value().id())))
        {""",
         """VoteType::Precommit, Threshold::Any))
        {"""),
    ], "whole"),
    # clause 1c: when a proposer sent two proposals, a validator decides the one that was not certified, and forks from the others
    ("wrong port: a commit certificate decides the first proposal stored for its round, whatever the value it certifies", [
        (MO, """    match first_for::<Ctx>(pk, r, id) {
        Some((sp, Validity::Valid)) => RoundInput::ProposalAndPrecommitValue(sp.message),
        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) }""",
         """    match (if pk.props(r).len() > 0 { Some(pk.props(r)[0]) } else { None }) {
        Some((sp, Validity::Valid)) => RoundInput::ProposalAndPrecommitValue(sp.message),
        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) }"""),
        (MUX, """        if let Some((signed_proposal, validity)) = self.proposal_and_validity_for_round_and_value(certificate_round, certificate_value_id) {
            if validity.is_valid() {""",
         """        let proposals = self.proposals_and_validities_for_round(certificate_round);
        if proposals.len() > 0 {
            let (signed_proposal, validity) = &proposals[0];
            if validity.is_valid() {"""),
    ], "whole"),
    # clause 2a: a validator is locked on a value it never precommitted, and refuses proposals that Algorithm 1 lets it accept
    ("wrong port: a validator that enters a new round takes the valid value as its lock", [
        (SM, "    let skip = |r: Round| Next::<Ctx> { s: State { step: Step::Unstarted, round: r, ..s }, timers",
         "    let skip = |r: Round| Next::<Ctx> { s: State { step: Step::Unstarted, round: r, locked: newer::<Ctx>(s), ..s }, timers"),
        (SM, "/// When `apply` does not panic:",
         """/// The lock a new round begins with.
pub open spec fn newer<Ctx: Context>(s: State<Ctx>) -> Option<RoundValue<Ctx::Value>> { if s.valid is Some { s.valid } else { s.locked } }

/// When `apply` does not panic:"""),
        (SM, """    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, ..state }, ISet::empty(), Some(Output::NewRound(round))),
{
    let new_state = state.with_round(round).with_step(Step::Unstarted);
""",
         """    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, locked: newer::<Ctx>(state), ..state }, ISet::empty(), Some(Output::NewRound(round))),
{
    let mut state = state;
    if let Some(v) = state.valid.as_ref() {
        let l = RoundValue { value: v.value.clone(), round: v.round };
        state.locked = Some(l);
    }
    let new_state = state.with_round(round).with_step(Step::Unstarted);
"""),
        (SM, "        &&& n.locked != s.locked ==> input is ProposalAndPolkaCurrent\n",
         ""),
    ], "whole"),
    # clause 2a: the proposal names a round without a polka for its value; the others wait for one and prevote nil, and the round is lost
    ("wrong port: a proposer sends its valid value again with the round of its lock (L16)", [
        (SM, "out: prop_out::<Ctx>(s1, me, v.value, v.round), valid: true },",
         "out: prop_out::<Ctx>(s1, me, v.value, pol_of::<Ctx>(s1, v)), valid: true },"),
        (SM, "ISet::empty(), prop_out::<Ctx>(state, *address, v.value, v.round)),",
         "ISet::empty(), prop_out::<Ctx>(state, *address, v.value, pol_of::<Ctx>(state, v))),"),
        (SM, "            let pol_round = round_value.round;\n",
         "            let pol_round = match &state.locked { Some(l) => l.round, None => round_value.round };\n"),
        (SM, "/// When `apply` does not panic:",
         """/// The round a proposal of the valid value names.
pub open spec fn pol_of<Ctx: Context>(s: State<Ctx>, v: RoundValue<Ctx::Value>) -> Round { match s.locked { Some(l) => l.round, None => v.round } }

/// When `apply` does not panic:"""),
    ], "whole"),
    # clause 2b: one stray certificate makes the validator forget its lock, and it can prevote against its own precommit
    ("wrong port: a commit certificate of another height is refused, and the round state is set back to its beginning first", [
        (D, """        if !self.height().eq(&certificate.height) {
            return Err(Error::InvalidCertificateHeight { certificate_height: certificate.height.clone(), consensus_height: self.height() });
        }

        let round = certificate.round;
""",
         """        if !self.height().eq(&certificate.height) {
            self.round_state = RoundState::new(self.height(), Round::Nil);
            return Err(Error::InvalidCertificateHeight { certificate_height: certificate.height.clone(), consensus_height: self.height() });
        }

        let round = certificate.round;
"""),
        (D, "        Some(e) => r == Err::<Option<RoundOutput<Ctx>>, Error<Ctx>>(e) && d1 == d0,",
         "        Some(e) => r == Err::<Option<RoundOutput<Ctx>>, Error<Ctx>>(e) && (msg is CommitCertificate || d1 == d0),"),
    ], "whole"),
    # clause 2b: a value with a polka is not proposed again two rounds later; validators locked on it prevote nil and the height stalls
    ("wrong port: a validator that leaves a round drops a valid value that is not of that round", [
        (SM, "    let skip = |r: Round| Next::<Ctx> { s: State { step: Step::Unstarted, round: r, ..s }, timers",
         "    let skip = |r: Round| Next::<Ctx> { s: State { step: Step::Unstarted, round: r, valid: young::<Ctx>(s), ..s }, timers"),
        (SM, "/// When `apply` does not panic:",
         """/// The valid value, if it is of this round.
pub open spec fn young<Ctx: Context>(s: State<Ctx>) -> Option<RoundValue<Ctx::Value>> { match s.valid { Some(v) if rv(v.round) < rv(s.round) => None, x => x } }

/// When `apply` does not panic:"""),
        (SM, """    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, ..state }, ISet::empty(), Some(Output::NewRound(round))),
{
""",
         """    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, valid: young::<Ctx>(state), ..state }, ISet::empty(), Some(Output::NewRound(round))),
{
    let mut state = state;
    let old = match state.valid.as_ref() { Some(v) => v.round.lt(&state.round), None => false };
    if old { state.valid = None; }
"""),
        (SM, "        &&& s.valid is Some ==> n.valid is Some\n",
         ""),
        (SM, "        &&& n.valid != s.valid ==> input is ProposalAndPolkaCurrent\n",
         ""),
    ], "whole"),
    # clause 3: for three validators of power 1 it says that 2 is enough for more than two thirds
    ("wrong port: `min_expected` rounds the fraction up in place of taking the next weight, and its contract says no more than that it is some weight", [
        (TY, """    /// Return the minimum expected weight to meet the threshold when applied to the given total.
    // [port, T8, T11]
    pub fn min_expected(&self, total: VotingPower) -> (r: VotingPower)
        requires self.denominator > 0,
        ensures
            r < u64::MAX || self.numerator < self.denominator ==> met(*self, r as int, total as int) && !met(*self, r - 1, total as int),
            r == u64::MAX ==> forall|w: int| 0 <= w < u64::MAX ==> !#[trigger] met(*self, w, total as int),
    {
        let n = self.numerator as u128;
        let d = self.denominator as u128;
        proof {
            assert(total * self.numerator <= u64::MAX * u64::MAX) by (nonlinear_arith)
                requires total <= u64::MAX, self.numerator <= u64::MAX;
            assert(u64::MAX * u64::MAX < u128::MAX - 1) by (compute);
        }
        let prod = total as u128 * n;
        proof {
            assert(prod / d <= prod) by (nonlinear_arith) requires d > 0, prod >= 0;
        }
        let min = prod / d + 1;
        proof {
            let p = prod as int;
            let q = (prod / d) as int;
            let di = d as int;
            assert(q * di <= p < (q + 1) * di) by (nonlinear_arith) requires q == p / di, di > 0, p >= 0;
            assert forall|w: int| w <= q implies !#[trigger] met(*self, w, total as int) by {
                assert(w * di <= q * di) by (nonlinear_arith) requires w <= q, di > 0;
            }
            assert(met(*self, q + 1, total as int));
            if self.numerator < self.denominator {
                assert(q <= total) by (nonlinear_arith)
                    requires q * di <= p, p == total * self.numerator, self.numerator < di, di > 0, total >= 0, q >= 0;
                assert(total > 0 ==> q < total) by (nonlinear_arith)
                    requires q * di <= p, p == total * self.numerator, self.numerator < di, di > 0, total >= 0, q >= 0;
            }
        }
        if min > u64::MAX as u128 { u64::MAX } else { min as u64 }
    }
}

""",
         """    /// Return the minimum expected weight to meet the threshold when applied to the given total.
    pub fn min_expected(&self, total: VotingPower) -> (r: VotingPower)
        requires self.denominator > 0,
    {
        let n = self.numerator as u128;
        let d = self.denominator as u128;
        proof {
            assert(total * self.numerator <= u64::MAX * u64::MAX) by (nonlinear_arith)
                requires total <= u64::MAX, self.numerator <= u64::MAX;
            assert(u64::MAX * u64::MAX + u64::MAX < u128::MAX) by (compute);
        }
        let min = (total as u128 * n + (d - 1)) / d;
        if min > u64::MAX as u128 { u64::MAX } else { min as u64 }
    }
}

"""),
    ], "whole"),
    # clause 3: a host that asks for more than all of the voting power (1/1) is told that the threshold is met
    ("wrong port: `is_met` compares the weights alone when the fraction is one or more, and every contract below it asks for a fraction less than one", [
        (TY, """        ensures b == met(*self, weight as int, total as int),
    {
""",
         """        ensures self.numerator < self.denominator ==> b == met(*self, weight as int, total as int),
    {
        if self.numerator >= self.denominator { return weight >= total; }
"""),
        (CT, """        requires self.values_weights.wf(), weight_sum(self.values_weights.value_weights.entries@) <= u64::MAX,
        ensures b == match threshold {""",
         """        requires self.values_weights.wf(), weight_sum(self.values_weights.value_weights.entries@) <= u64::MAX, param.numerator < param.denominator,
        ensures b == match threshold {"""),
        (RV, """distinct(vals), total(vals) <= u64::MAX,
        ensures b == match threshold {""",
         """distinct(vals), total(vals) <= u64::MAX, param.numerator < param.denominator,
        ensures b == match threshold {"""),
    ], "whole"),
    # clause 3: with stakes above a third of `u64::MAX` the product wraps in a release build, and a minority passes for a quorum
    ("wrong port: the vote keeper multiplies in 64 bits, and the host's validator set has to promise a total that leaves room for it (trait changed along with the code)", [
        (TY, "            t::total(powers(self.vals())) <= u64::MAX;",
         "            3 * t::total(powers(self.vals())) <= u64::MAX;"),
        (TA, "        distinct(powers(s.vals())), total(powers(s.vals())) <= u64::MAX,\n",
         "        distinct(powers(s.vals())), 3 * total(powers(s.vals())) <= u64::MAX,\n"),
        (VK, "    requires round.wf(vals, r), distinct(vals), total(vals) == total_weight, standard(thresholds),\n",
         "    requires round.wf(vals, r), distinct(vals), total(vals) == total_weight, standard(thresholds), 3 * total(vals) <= u64::MAX,\n"),
        (VK, """    if thresholds.quorum.is_met(weight, total_weight) {
        match value {""",
         """    if (weight >= total_weight && weight > 0) || (weight < total_weight && 3 * weight > 2 * total_weight) {
        match value {"""),
    ], "whole"),
    # clause 4: a validator that is not the proposer sends a proposal, and is taken for an equivocator or ignored
    ("wrong port: a value that the host gives for an earlier round is proposed in the present one (L18)", [
        (SM, "            Input::ProposeValue(v) => if s.step == Step::Propose && here {",
         "            Input::ProposeValue(v) => if s.step == Step::Propose {"),
        (SM, "        (Step::Propose, Input::ProposeValue(value)) if this_round => {",
         "        (Step::Propose, Input::ProposeValue(value)) => {"),
    ], "whole"),
    # clause 4: the proposal on the network is not the one the state machine made; locked validators prevote nil because they are not told of the polka
    ("wrong port: the proposal handed out says that it names no polka, and `raise` says the same", [
        (D, "outputs.push(Output::Propose(proposal)); },",
         "outputs.push(Output::Propose(Proposal { pol_round: Round::Nil, ..proposal })); },"),
        (OU, "        t::Out::Net(t::Msg::Prop(p)) => Output::Propose(prop_of::<Ctx>(p)),",
         "        t::Out::Net(t::Msg::Prop(p)) => Output::Propose(Proposal::<Ctx> { pol_round: Round::Nil, ..prop_of::<Ctx>(p) }),"),
    ], "whole"),
    # clause 4: the validator goes on to the next step as if it had voted; the others miss its vote and may never see two thirds of precommits
    ("wrong port: a precommit for nil is not handed out when there is a valid value", [
        (D, """                            valid.value.id().eq(value_id)
                        } else {
                            true
""",
         """                            valid.value.id().eq(value_id)
                        } else {
                            false
"""),
        (D, "            outputs@ == old(outputs)@.push(Output::Vote(vote)),\n",
         "            outputs@ == (if held_back::<Ctx>(*old(self), vote) { old(outputs)@ } else { old(outputs)@.push(Output::Vote(vote)) }),\n"),
        (D, """            self.last_precommit == (if vote.typ == VoteType::Precommit { Some(vote) } else { old(self).last_precommit }),
    {
""",
         """            self.last_precommit == (if vote.typ == VoteType::Precommit && !held_back::<Ctx>(*old(self), vote) { Some(vote) } else { old(self).last_precommit }),
    {
"""),
        (D, "/// A driver that has not begun its height.\n",
         """/// The vote is not handed out.
pub open spec fn held_back<Ctx: Context>(d: Driver<Ctx>, vote: Vote<Ctx>) -> bool { vote.typ == VoteType::Precommit && vote.value is Nil && d.round_state.valid is Some }

/// A driver that has not begun its height.
"""),
    ], "whole"),
    # clause 5: the validator holds the proposal and the polka it names, and still prevotes nil when its timer elapses
    ("wrong port: a proposal that names a polka is not looked at when the round already has a proposal for its value", [
        (MUX, """            r == mux_prop::<Ctx>(self.vote_keeper, self.round_state, signed_proposal.message, validity),
    {
""",
         """            r == mux_prop::<Ctx>(self.vote_keeper, self.round_state, signed_proposal.message, validity) || (r is None && seen_value::<Ctx>(old(self).proposal_keeper, signed_proposal.message)),
    {
"""),
        (MUX, """        let proposal = signed_proposal.message.clone();
        let ghost m = signed_proposal.message;
""",
         """        let proposal = signed_proposal.message.clone();
        let ghost m = signed_proposal.message;
        // A proposal for this value was looked at already.
        let seen_before = proposal.pol_round().is_defined()
            && self.proposal_and_validity_for_round_and_value(proposal.round(), proposal.value().id()).is_some();
"""),
        (MUX, "        self.multiplex_proposal(proposal, validity)\n",
         """        if seen_before { return None; }
        self.multiplex_proposal(proposal, validity)
"""),
        (MO, "/// The polka the proposal names is there, of an earlier round.\n",
         """/// The round has a proposal for the same value, and this one names a polka.
pub open spec fn seen_value<Ctx: Context>(pk: ProposalKeeper<Ctx>, p: Proposal<Ctx>) -> bool {
    p.pol_round != Round::Nil && place_id::<Ctx>(pk.props(p.round), pid::<Ctx>(p)) >= 0
}

/// The polka the proposal names is there, of an earlier round.
"""),
        (TK, """        picked == mux_prop::<Ctx>(dm.vote_keeper, dm.round_state, p.message, ok),
    ensures
""",
         """        picked == mux_prop::<Ctx>(dm.vote_keeper, dm.round_state, p.message, ok) || (picked is None && seen_value::<Ctx>(dr.proposal_keeper, p.message)),
    ensures
"""),
        (AR, "        mux_prop::<Ctx>(vk, rs, p.message, ok) matches Some(x) ==> l.contains((p.message.round, x)),\n",
         "        seen_value::<Ctx>(pk, p.message) || (mux_prop::<Ctx>(vk, rs, p.message, ok) matches Some(x) ==> l.contains((p.message.round, x))),\n"),
        (AR, "    if let Some(x) = mux_prop::<Ctx>(vk, rs, m, ok) { assert(l.contains((r, x))); }\n",
         """    let before = seen_value::<Ctx>(pk, m);
    let j0 = place_id::<Ctx>(ps, pid::<Ctx>(m));
    lemma_place_id::<Ctx>(ps, pid::<Ctx>(m));
    if before {
        // the first proposal for the value has the same verdict
        assert(prop_in::<Ctx>(c, s, pk.props(r)[j0].0.message, pk.props(r)[j0].1 == Validity::Valid));
        assert(s.props.contains((prop_v::<Ctx>(ps[j0].0.message), ps[j0].1 == Validity::Valid)));
        assert(s.props.contains((prop_v::<Ctx>(m), ok == Validity::Valid)));
        assert(ps[j0].1 == ok);
        lemma_place_id::<Ctx>(ps1, pid::<Ctx>(m));
        assert(ps1[j0] == ps[j0]);
        assert(place_id::<Ctx>(ps1, pid::<Ctx>(m)) <= j0);
        assert(ps1[place_id::<Ctx>(ps1, pid::<Ctx>(m))] == ps[place_id::<Ctx>(ps1, pid::<Ctx>(m))]);
        assert(place_id::<Ctx>(ps1, pid::<Ctx>(m)) == j0);
    } else if let Some(x) = mux_prop::<Ctx>(vk, rs, m, ok) { assert(l.contains((r, x))); }
"""),
        (AR, """            lemma_first_stored::<Ctx>(pk, pk1, p, ok, q, x);
            assert(l.contains((r, RoundInput::ProposalAndPrecommitValue(m))));
""",
         """            lemma_first_stored::<Ctx>(pk, pk1, p, ok, q, x);
            if before { assert(first_for::<Ctx>(pk, r, pid::<Ctx>(m)) == first_for::<Ctx>(pk1, r, pid::<Ctx>(m))); assert(false); }
            assert(l.contains((r, RoundInput::ProposalAndPrecommitValue(m))));
"""),
        (AR, """            assert(!valid_first::<Ctx>(pk, rs.round, y));
            assert(mux_prop""",
         """            assert(!valid_first::<Ctx>(pk, rs.round, y));
            if before { assert(first_for::<Ctx>(pk, r, pid::<Ctx>(m)) == first_for::<Ctx>(pk1, r, pid::<Ctx>(m))); assert(false); }
            assert(mux_prop"""),
        (AR, """                } else {
                    assert(mux_prop::<Ctx>(vk, rs, m, ok) is Some);
""",
         """                } else if before {
                    assert(first_for::<Ctx>(pk1, rs.round, pid::<Ctx>(m)) == Some(ps[j0]));
                    assert(x == ps[j0]);
                    assert(false);
                } else {
                    assert(mux_prop::<Ctx>(vk, rs, m, ok) is Some);
"""),
    ], "whole"),
    # clause 5: the validator has the proposal and the polka and does nothing; it prevotes nil when its timer elapses
    ("wrong port: a polka certificate of the earlier round that the stored proposal names is stored and not acted on (L28)", [
        (MO, "                    if p.pol_round == r { Some((p.round, RoundInput::ProposalAndPolkaPrevious(p))) }\n",
         "                    if p.pol_round == r { None }\n"),
        (MUX, """                if proposal.pol_round() == certificate_round {
                    Some((proposal.round(), RoundInput::ProposalAndPolkaPrevious(proposal.clone())))
""",
         """                if proposal.pol_round() == certificate_round {
                    None
"""),
    ], "whole"),
    # clause 5: a proposal that arrived before the round started, with the polka it names, is overlooked and the validator prevotes nil
    ("wrong port: when a round starts, only the stored proposals that name no polka are looked at", [
        (MO, "        Step::Propose => match mux_prop::<Ctx>(vk, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },\n",
         "        Step::Propose => if p.pol_round != Round::Nil { None } else { match mux_prop::<Ctx>(vk, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None } },\n"),
        (MUX, """                Step::Propose => {
                    if let Some(input)""",
         """                Step::Propose if proposal.pol_round().is_nil() => {
                    if let Some(input)"""),
    ], "whole"),
    # clause 6: the host is told `InvalidVoteHeight` with two equal heights and looks for a peer that lags, not for a stranger
    ("wrong port: a vote of an unknown validator is refused as a vote of another height, and `refusal` says so too", [
        (D, "            return Err(Error::ValidatorNotFound(vote.message.validator_address().clone()));\n",
         "            return Err(Error::InvalidVoteHeight { vote_height: vote.message.height().clone(), consensus_height: self.height() });\n"),
        (CL, "{ Some(Error::ValidatorNotFound(v.message.validator_address)) } else { None },",
         "{ Some(Error::InvalidVoteHeight { vote_height: v.message.height, consensus_height: h }) } else { None },"),
    ], "whole"),
    # clause 6: a polka of an earlier round that a proposal names is never completed, and the validator prevotes nil for a value it should accept
    ("wrong port: a vote of a round before the present one is dropped, and `kept` allows it", [
        (D, """        let ghost dh = *self;

        let kept_output = self.vote_keeper.apply_vote(vote, this_round);
""",
         """        let ghost dh = *self;
        if vote_round.lt(&this_round) {
            proof {
                assert(dh.held() && kept::<Ctx>(d0, msg, dh));
                assert(taken::<Ctx>(d0, msg, dh));
                if no_split::<Sh<Ctx>>(d0.me(), dh.st()) { lemma_fair_less::<Sh<Ctx>>(d0.me(), d0.st(), dh.st()); }
                lemma_as_before::<Ctx>(d0.past());
                assert(super::super::votekeeper::keeper::answer::<Ctx>(d0.vote_keeper, msg->Vote_0, d0.round_state.round, false) is None ==> amounts_to::<Ctx>(d0, msg) is None) by { reveal(amounts_to); }
                assert(dh.owes(ISet::empty(), d0.past()));
                lemma_applied_none::<Ctx>(d0, msg, dh);
            }
            return Ok(None);
        }

        let kept_output = self.vote_keeper.apply_vote(vote, this_round);
"""),
        (CL, "        Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, false, o),\n",
         "        Input::Vote(v) => (rv(v.message.round) < rv(d0.round_state.round) && vk1 == vk0) || exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, false, o),\n"),
        (CL, "        Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| #[trigger] vote_applied::<Ctx>(vk0, vk1, v, r, false, o) && {\n",
         "        Input::Vote(v) => (rv(v.message.round) < rv(r) && vk1 == vk0 && c1 == c0) || exists|o: Option<VKOutput<ValueId<Ctx>>>| #[trigger] vote_applied::<Ctx>(vk0, vk1, v, r, false, o) && {\n"),
    ], "whole"),
    # clause 6: the host is told that new evidence was kept when the pair was known or the validator's three places are taken
    ("wrong port: `record_evidence` answers true for a pair that it did not keep, and `evidence_added` leaves the answer open", [
        (PK, """                self.map.insert(address, evidence);
                retained
""",
         """                self.map.insert(address, evidence);
                true
"""),
        (PK, """    &&& retained == !(has_messages::<Ctx>(e.pairs(a), x.message, y.message) || e.pairs(a).len() >= MAX_EVIDENCE_PER_VALIDATOR)
    &&& e_.pairs(a) == (if retained {""",
         """    let new = !(has_messages::<Ctx>(e.pairs(a), x.message, y.message) || e.pairs(a).len() >= MAX_EVIDENCE_PER_VALIDATOR);
    &&& new ==> retained
    &&& e_.pairs(a) == (if new {"""),
    ], "whole"),
    # clause 5: a validator whose host is slow to start the round has the quorum and starts no timer, though spec.md says the timer is possible in that step as in any other; it is late in leaving the round
    ("wrong port: two thirds of precommits that are complete before the host has started the round do not start the precommit timer (L47)", [
        (SM, "            Input::PrecommitAny => if here {\n",
         "            Input::PrecommitAny => if here && s.step != Step::Unstarted {\n"),
        (SM, "        (_, Input::PrecommitAny) if this_round => {\n",
         "        (_, Input::PrecommitAny) if this_round && state.step != Step::Unstarted => {\n"),
    ], "whole"),
    # clause 6: The host starts a round with a proposer that is not in the set, or hands over a decided value while it is so, and is told that all went well; the round never starts and nothing is decided.
    ("wrong port: `process` returns `Ok` with no outputs when the named proposer is no validator, in place of `Err(ProposerNotFound)`", [
        (D, """            Err(e) => {
                proof { if refusal""",
         """            Err(e) => {
                // The host will name another proposer: nothing to report
                if matches!(e, Error::ProposerNotFound(_)) {
                    let none: Vec<Output<Ctx>> = Vec::new();
                    proof {
                        lemma_no_todo::<Ctx>(self.pending_inputs@);
                        let xs = Seq::<t::Out<Sh<Ctx>>>::empty();
                        lemma_exactly_none::<Ctx>(h);
                        assert(none@ =~= Seq::empty());
                        assert(exactly::<Ctx>(h, none@, xs));
                        assert(self.handed() =~= d0.handed() + xs);
                        let more = choose|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, m, *self, more);
                        lemma_prompt::<Ctx>(d0, m, *self, todo_of::<Ctx>(self.pending_inputs@));
                        lemma_worked_off::<Ctx>(d0, *self, m);
                        lemma_processed::<Ctx>(d0, m, *self, Ok(none), more, xs);
                    }
                    return Ok(none);
                }
                proof { if refusal"""),
    ], "whole"),
    # clause 6: A commit certificate or the last of two thirds of votes arrives before the first round is started; the driver files it as dealt with, does not act on it, and tells the host that the call succeeded.
    ("wrong port: `process` returns `Ok` with no outputs when a quorum or a certificate arrives before the first round, in place of `Err(NoProposer)`", [
        (D, """            Err(e) => {
                proof { if refusal""",
         """            Err(e) => {
                // No round yet: nothing to report
                if matches!(e, Error::NoProposer(_, _)) {
                    let none: Vec<Output<Ctx>> = Vec::new();
                    proof {
                        lemma_no_todo::<Ctx>(self.pending_inputs@);
                        let xs = Seq::<t::Out<Sh<Ctx>>>::empty();
                        lemma_exactly_none::<Ctx>(h);
                        assert(none@ =~= Seq::empty());
                        assert(exactly::<Ctx>(h, none@, xs));
                        assert(self.handed() =~= d0.handed() + xs);
                        let more = choose|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, m, *self, more);
                        lemma_prompt::<Ctx>(d0, m, *self, todo_of::<Ctx>(self.pending_inputs@));
                        lemma_worked_off::<Ctx>(d0, *self, m);
                        lemma_processed::<Ctx>(d0, m, *self, Ok(none), more, xs);
                    }
                    return Ok(none);
                }
                proof { if refusal"""),
    ], "whole"),
    # clause 6: After such a `NewRound` for round 3 an ordinary vote arrives; the call returns `Ok`, and `round()` says that no round was ever started. Votes of round 3 now count as votes of a later round.
    ("wrong port: while the proposer last named is no validator, a call that hands out nothing sets the driver's round back to `Nil`", [
        (D, """                let none: Vec<Output<Ctx>> = Vec::new();
                proof {
                    lemma_no_todo::<Ctx>(self.pending_inputs@);
""",
         """                let none: Vec<Output<Ctx>> = Vec::new();
                // Without a proposer from the set the round has not begun
                let ghost dq = *self;
                if self.proposer.is_some() && self.get_proposer().is_err() {
                    self.round_state.round = Round::Nil;
                }
                proof {
                    assert(self.me() == dq.me() && self.st() == dq.st() && self.log == dq.log);
                    if self.round_state.round != dq.round_state.round {
                        assert(!dq.live() && !self.live());
                        assert(!self.orderly@);
                        assert(same::<Ctx>(self.round_state, self.st()));
                        assert(self.certificates_held());
                    }
                    assert(self.held());
                    let more0 = choose|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d0, m, dq, more);
                    assert(new_rules::<Ctx>(d0, m, *self, more0));
                    assert(prompt_but::<Ctx>(d0, m, *self, todo_of::<Ctx>(self.pending_inputs@)));
                    lemma_no_todo::<Ctx>(self.pending_inputs@);
"""),
    ], "whole"),
    # clause 5b, 5 (L47): Two thirds have prevoted, so the prevote timer was started; later two thirds have precommitted, not all for one value. The precommit timer never starts, and the validator stays in the round until a value is decided or a third of the power is heard in a later round; with all validators running this, neither need ever happen.
    ("wrong port: the precommit timer is not started when the prevote timer of the round was; `has`, by which the timers are read, says that it was (definition changed with the code)", [
        (ST, "        ensures r.bits == 0, forall|k: TimeoutKind| !#[trigger] r.has(k),\n",
         "        ensures r.bits == 0, forall|k: TimeoutKind| !#[trigger] r.bit_set(k),\n"),
        (ST, "        ensures self.bits == 0, forall|k: TimeoutKind| !#[trigger] self.has(k),\n",
         "        ensures self.bits == 0, forall|k: TimeoutKind| !#[trigger] self.bit_set(k),\n"),
        (ST, "            b == (bit_of(timeout) is Some && !old(self).has(timeout)),\n",
         "            b == (bit_of(timeout) is Some && !old(self).bit_set(timeout)),\n"),
        (ST, "            forall|k: TimeoutKind| #[trigger] self.has(k) == (old(self).has(k) || (k == timeout && bit_of(k) is Some)),\n",
         "            forall|k: TimeoutKind| #[trigger] self.bit_set(k) == (old(self).bit_set(k) || (k == timeout && bit_of(k) is Some)),\n"),
        (ST, """            r.height == height, r.round == round, r.step == Step::Unstarted, r.locked is None, r.valid is None, r.decision is None,
            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.has(k),
""",
         """            r.height == height, r.round == round, r.step == Step::Unstarted, r.locked is None, r.valid is None, r.decision is None,
            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.bit_set(k),
"""),
        (ST, """            r == (State::<Ctx> { round, scheduled_timeouts: r.scheduled_timeouts, ..self }),
            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.has(k),
""",
         """            r == (State::<Ctx> { round, scheduled_timeouts: r.scheduled_timeouts, ..self }),
            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.bit_set(k),
"""),
        (ST, "            b == (bit_of(timeout) is Some && !old(self).scheduled_timeouts.has(timeout)),\n",
         "            b == (bit_of(timeout) is Some && !old(self).scheduled_timeouts.bit_set(timeout)),\n"),
        (ST, "            forall|k: TimeoutKind| #[trigger] self.scheduled_timeouts.has(k) == (old(self).scheduled_timeouts.has(k) || (k == timeout && bit_of(k) is Some)),\n",
         "            forall|k: TimeoutKind| #[trigger] self.scheduled_timeouts.bit_set(k) == (old(self).scheduled_timeouts.bit_set(k) || (k == timeout && bit_of(k) is Some)),\n"),
        (ST, "            forall|k: TimeoutKind| !#[trigger] self.scheduled_timeouts.has(k),\n",
         "            forall|k: TimeoutKind| !#[trigger] self.scheduled_timeouts.bit_set(k),\n"),
        (ST, "            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.has(k),\n",
         "            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.bit_set(k),\n"),
        (ST, "    ISet::new(|c: Clock| match c { Clock::Propose => t.has(TimeoutKind::Propose), Clock::Prevote => t.has(TimeoutKind::Prevote), Clock::Precommit => t.has(TimeoutKind::Precommit) })\n",
         "    ISet::new(|c: Clock| match c { Clock::Propose => t.bit_set(TimeoutKind::Propose), Clock::Prevote => t.bit_set(TimeoutKind::Prevote), Clock::Precommit => t.bit_set(TimeoutKind::Precommit) })\n"),
        (ST, """    /// The timer was scheduled in this round.
    pub open spec fn has(&self, k: TimeoutKind) -> bool {
        match bit_of(k) { Some(m) => self.bits & m != 0, None => false }
    }
""",
         """    /// The timer's bit is set.
    pub open spec fn bit_set(&self, k: TimeoutKind) -> bool {
        match bit_of(k) { Some(m) => self.bits & m != 0, None => false }
    }

    /// The round has this timer. One timer is enough to get past the votes: the prevote timer serves for the precommits too.
    pub open spec fn has(&self, k: TimeoutKind) -> bool {
        self.bit_set(k) || (k == TimeoutKind::Precommit && self.bit_set(TimeoutKind::Prevote))
    }

    /// Whether the round has a timer that ends the wait for precommits.
    pub fn has_vote_timer(&self) -> (b: bool)
        ensures b == self.has(TimeoutKind::Precommit),
    { self.bits & 4u8 != 0 || self.bits & 2u8 != 0 }
"""),
        (SM, "!#[trigger] x.has(k)",
         "!#[trigger] x.bit_set(k)"),
        (SM, "            Input::PrecommitAny => if here {\n",
         "            Input::PrecommitAny => if here && !s.scheduled_timeouts.has(TimeoutKind::Precommit) {\n"),
        (SM, "        (_, Input::PrecommitAny) if this_round => {\n",
         "        (_, Input::PrecommitAny) if this_round && !state.scheduled_timeouts.has_vote_timer() => {\n"),
        (GL, "!#[trigger] d.round_state.scheduled_timeouts.has(k)",
         "!#[trigger] d.round_state.scheduled_timeouts.bit_set(k)"),
        (SE, "        rs.scheduled_timeouts.has(TimeoutKind::Precommit) == timers_v(rs.scheduled_timeouts).contains(t::Clock::Precommit),\n",
         "        rs.scheduled_timeouts.has(TimeoutKind::Precommit) == (timers_v(rs.scheduled_timeouts).contains(t::Clock::Precommit) || timers_v(rs.scheduled_timeouts).contains(t::Clock::Prevote)),\n"),
        (SE, "        rs2.scheduled_timeouts.has(TimeoutKind::Precommit) == timers_v(rs2.scheduled_timeouts).contains(t::Clock::Precommit),\n",
         "        rs2.scheduled_timeouts.has(TimeoutKind::Precommit) == (timers_v(rs2.scheduled_timeouts).contains(t::Clock::Precommit) || timers_v(rs2.scheduled_timeouts).contains(t::Clock::Prevote)),\n"),
        (PR, "    ensures rs.scheduled_timeouts.has(TimeoutKind::Precommit) == timers_v(rs.scheduled_timeouts).contains(crate::protocol::Tendermint::types::Clock::Precommit),\n",
         """    ensures rs.scheduled_timeouts.has(TimeoutKind::Precommit) == (timers_v(rs.scheduled_timeouts).contains(crate::protocol::Tendermint::types::Clock::Precommit)
        || timers_v(rs.scheduled_timeouts).contains(crate::protocol::Tendermint::types::Clock::Prevote)),
"""),
        (PR, """    let (rs0, rs1) = (d0.round_state, d1.round_state);
    lemma_timer_bit::<Ctx>(rs1);
""",
         """    let (rs0, rs1) = (d0.round_state, d1.round_state);
    lemma_timer_bit::<Ctx>(rs1);
    lemma_timer_bit::<Ctx>(dm.round_state);
"""),
    ], "whole"),
    # clause 5 (L36): The valid proposal is stored and two thirds of prevotes for it arrive, but its proposer also sent a malformed one for another value: the validator neither locks nor precommits, and precommits nil when the prevote timer ends.
    ("wrong port: while the round holds a proposal that names a polka of this round or a later one, a polka for any other value leaves no lock and no precommit", [
        (MO, "/// The polka the proposal names is there, of an earlier round.\n",
         """/// No stored proposal of the round names a polka of the round itself or of a later one.
pub open spec fn regular<Ctx: Context>(pk: ProposalKeeper<Ctx>, r: Round) -> bool {
    forall|i: int| 0 <= i < pk.props(r).len() ==> rv((#[trigger] pk.props(r)[i]).0.message.pol_round) < rv(r)
}

/// The polka the proposal names is there, of an earlier round.
"""),
        (MO, "                } else if p.round == r && ok == Validity::Valid { (r, RoundInput::ProposalAndPolkaCurrent(p)) }\n",
         "                } else if p.round == r && ok == Validity::Valid && regular::<Ctx>(pk, rs.round) { (r, RoundInput::ProposalAndPolkaCurrent(p)) }\n"),
        (MUX, """        match new_threshold {
            VKOutput::PolkaAny =>""",
         """        let regular_round = self.is_regular_round(self.round());
        match new_threshold {
            VKOutput::PolkaAny =>"""),
        (MUX, "                        _ if round_match && validity.is_valid() => (\n",
         "                        _ if round_match && validity.is_valid() && regular_round => (\n"),
        (MUX, "    /// After a step change, check for inputs to be sent to the round state machine.\n",
         """    /// Whether no stored proposal of the round names a polka of the round itself or of a later one.
    fn is_regular_round(&self, round: Round) -> (b: bool)
        requires self.keepers_ok(),
        ensures b == regular::<Ctx>(self.proposal_keeper, round),
    {
        let ps = self.proposals_and_validities_for_round(round);
        let mut i: usize = 0;
        while i < ps.len()
            invariant
                0 <= i <= ps@.len(), ps@ == self.proposal_keeper.props(round),
                forall|j: int| 0 <= j < i ==> rv((#[trigger] self.proposal_keeper.props(round)[j]).0.message.pol_round) < rv(round),
            decreases ps@.len() - i,
        {
            if !ps[i].0.message.pol_round().lt(&round) {
                assert(!(rv(self.proposal_keeper.props(round)[i as int].0.message.pol_round) < rv(round)));
                return false;
            }
            i += 1;
        }
        true
    }

    /// After a step change, check for inputs to be sent to the round state machine.
"""),
        (SE, "    first_for::<Ctx>(pk, r, id) matches Some(x) && x.0.message.pol_round == r\n",
         "    !regular::<Ctx>(pk, r)\n"),
    ], "whole"),
    # clause 3: A host that asks the vote keeper whether the threshold `compute_threshold` returned for a round is met is told yes for `Unreached`: a round without a single vote has its threshold.
    ("wrong port: `is_threshold_met` answers true for `Threshold::Unreached`, with no votes at all; the contracts of the three functions that ask say the same", [
        (CT, """            Threshold::Any => met(param, weight_sum(self.values_weights.value_weights.entries@) as int, total_weight as int),
            Threshold::Unreached => false,
""",
         """            Threshold::Any => met(param, weight_sum(self.values_weights.value_weights.entries@) as int, total_weight as int),
            Threshold::Unreached => true,
"""),
        (CT, "            Threshold::Unreached => false,\n",
         "            Threshold::Unreached => true,\n"),
        (RV, "            Threshold::Unreached => false,\n",
         "            Threshold::Unreached => true,\n"),
        (VK, "            Threshold::Unreached => false,\n",
         "            Threshold::Unreached => true,\n"),
        (VK, """                }
                false
            },
        }
    }

    /// Return the polka certificate for the given round and value, if one has
""",
         """                }
                matches!(threshold, Threshold::Unreached)
            },
        }
    }

    /// Return the polka certificate for the given round and value, if one has
"""),
    ], "whole"),
    # clause 1a: A peer sends value B with round 2 while the stored certificate of round 2 is for A: this validator decides B, the others A.
    ("wrong port: a synced value is decided when a commit certificate of its round is stored, whatever value that certifies; `refusal` says the same", [
        (D, "        let certificate = match self.commit_certificate(round, &value_id) {\n",
         "        let certificate = match self.vote_keeper.commit_certificate_for_round(round) {\n"),
        (CL, "        Input::SyncDecision(p) => if !certified::<Ctx>(d.vote_keeper, p.round, pid::<Ctx>(p)) {",
         "        Input::SyncDecision(p) => if d.vote_keeper.commit_certificates.spec_get(p.round) is None {"),
    ], "whole"),
    # clause 1a: Two thirds of precommits of another round, or a second synced value, arrive after the decision: the host gets a second `Decide` for the height and commits a block twice.
    ("wrong port: a decided validator hands out `Decide` again whenever a proposal with a quorum of precommits is fed to it", [
        (SM, "    if s.step == Step::Commit { ignored } else {\n",
         """    if s.step == Step::Commit {
        match input { Input::ProposalAndPrecommitValue(p) => Next { s, timers: tm, out: Some(Output::Decision(s.round, p)), valid: true }, _ => ignored }
    } else {
"""),
        (SM, "        (Step::Commit, _) => Transition::invalid(state),\n",
         """        (Step::Commit, Input::ProposalAndPrecommitValue(proposal)) => {
            let round = state.round;
            Transition::to(state).with_output(Output::decision(round, proposal))
        }
        (Step::Commit, _) => Transition::invalid(state),
"""),
    ], "whole"),
    # clause 1b: No value has two thirds of prevotes in round 4, and the validator precommits the value it saw a polka for in round 1: a precommit for a value with no polka in its round.
    ("wrong port: when the prevote timer ends (L61) the validator precommits its valid value in place of nil", [
        (SM, "            Input::TimeoutPrevote => if s.step == Step::Prevote && here { step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil)) } else { ignored },\n",
         """            Input::TimeoutPrevote => if s.step == Step::Prevote && here {
                step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, match s.valid { Some(v) => NilOrVal::Val(v.value.spec_id()), None => NilOrVal::Nil }))
            } else { ignored },
"""),
        (SM, """        (Step::Prevote, Input::TimeoutPrevote) if this_round => {
            precommit_nil(ctx, state, info.address)
        }
""",
         """        (Step::Prevote, Input::TimeoutPrevote) if this_round => {
            let id = match &state.valid { Some(v) => NilOrVal::Val(v.value.id()), None => NilOrVal::Nil };
            let output = Output::precommit(ctx, state.height.clone(), state.round, id, info.address.clone());
            Transition::to(state.with_step(Step::Precommit)).with_output(output)
        }
"""),
    ], "whole"),
    # clause 1b: Two thirds prevoted v in round 1 and nobody else prevotes it in round 3; the last prevote of round 1 arrives and the validator precommits v in round 3.
    ("wrong port: at the prevote step the polka of an earlier round that the proposal names makes the validator lock and precommit its value", [
        (SM, """                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, again::<Ctx>(s, p)))
            } else { ignored },
""",
         """                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, again::<Ctx>(s, p)))
            } else if s.step == Step::Prevote && here && pol_ok::<Ctx>(s, p) {
                Next { s: State { step: Step::Precommit, locked: val(p), valid: val(p), ..s }, timers: tm,
                    out: vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Val(p.value.spec_id())), valid: true }
            } else { ignored },
"""),
        (SM, """        // L61
        (Step::Prevote, Input::TimeoutPrevote) if this_round => {
""",
         """        // The polka the proposal names has come
        (Step::Prevote, Input::ProposalAndPolkaPrevious(proposal))
            if this_round && is_valid_pol_round(&state, proposal.pol_round()) =>
        {
            precommit(ctx, state, info.address, proposal)
        }

        // L61
        (Step::Prevote, Input::TimeoutPrevote) if this_round => {
"""),
    ], "whole"),
    # clause 1c: A validator that gets the proposal last sees the prevotes, decides at once, and the others go on to decide another value in a later round.
    ("wrong port: a valid proposal that arrives is decided on two thirds of prevotes for its value (L49 read with the wrong kind of vote), in the multiplexer and its model", [
        (MUX, "                || self.vote_keeper.is_threshold_met(&proposal.round(), VoteType::Precommit, Threshold::Value(proposal.value().id())))\n",
         "                || self.vote_keeper.is_threshold_met(&proposal.round(), VoteType::Prevote, Threshold::Value(proposal.value().id())))\n"),
        (MO, "(certified::<Ctx>(vk, p.round, id) || reached::<Ctx>(vk, p.round, VoteType::Precommit, NilOrVal::Val(id)))",
         "(certified::<Ctx>(vk, p.round, id) || reached::<Ctx>(vk, p.round, VoteType::Prevote, NilOrVal::Val(id)))"),
    ], "whole"),
    # clause 1c: The certificate of the last height for value v arrives late; the driver at this height decides v again if it was proposed in the same round, while the others vote on.
    ("wrong port: a commit certificate is taken whatever height it is for, and `refusal` does not refuse one of another height", [
        (D, """        if !self.height().eq(&certificate.height) {
            return Err(Error::InvalidCertificateHeight { certificate_height: certificate.height.clone(), consensus_height: self.height() });
        }

        let round = certificate.round;
""",
         "        let round = certificate.round;\n"),
        (CL, "        Input::CommitCertificate(x) => if x.height != h { Some(Error::InvalidCertificateHeight { certificate_height: x.height, consensus_height: h }) } else { None },\n",
         "        Input::CommitCertificate(x) => None,\n"),
    ], "whole"),
    # clause 2a: A validator locked on A prevotes B on B's earlier polka, B gets no polka, and in the next round it prevotes any fresh value: `locked` is `None` after a precommit for A.
    ("wrong port: prevoting a proposal on an earlier polka (L28) that outranks the lock also drops the lock, which Algorithm 1 does only by a new polka (L36)", [
        (SM, "/// The proposal names an earlier round's polka.\n",
         """/// The lock after L28: gone when the proposal's polka is newer and for another value.
pub open spec fn lock_after<Ctx: Context>(s: State<Ctx>, p: Proposal<Ctx>) -> Option<RoundValue<Ctx::Value>> {
    match s.locked { Some(l) => if rv(l.round) <= rv(p.pol_round) && l.value.spec_id() != p.value.spec_id() { None } else { s.locked }, None => None }
}

/// The proposal names an earlier round's polka.
"""),
        (SM, "                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, again::<Ctx>(s, p)))\n",
         "                Next::<Ctx> { s: State { step: Step::Prevote, locked: lock_after::<Ctx>(s, p), ..s }, timers: tm, out: vote_out::<Ctx>(s, me, VoteType::Prevote, again::<Ctx>(s, p)), valid: true }\n"),
        (SM, "    ensures gives::<Ctx>(t, State { step: Step::Prevote, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Prevote, again::<Ctx>(state, *proposal))),\n",
         "    ensures gives::<Ctx>(t, State { step: Step::Prevote, locked: lock_after::<Ctx>(state, *proposal), ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Prevote, again::<Ctx>(state, *proposal))),\n"),
        (SM, """        None => {
            // not locked, prevote the value
            NilOrVal::Val(proposed)
        }
    };

    let output = Output::Vote(new_prevote(ctx, state.height.clone(), state.round, value, address.clone()));
    Transition::to(state.with_step(Step::Prevote)).with_output(output)
}

/// Received a complete proposal for an empty or invalid value""",
         """        None => {
            // not locked, prevote the value
            NilOrVal::Val(proposed)
        }
    };
    let unlock = match &state.locked { Some(locked) => locked.round.le(&vr) && !locked.value.id().eq(&proposal.value().id()), None => false };

    let output = Output::Vote(new_prevote(ctx, state.height.clone(), state.round, value, address.clone()));
    let mut next = state.with_step(Step::Prevote);
    if unlock {
        next.locked = None;
    }
    Transition::to(next).with_output(output)
}

/// Received a complete proposal for an empty or invalid value"""),
    ], "whole"),
    # clause 2a: When this validator is the next proposer it proposes a value that nobody prevoted, naming a polka of a round that has none; the others wait for that polka until their timers end.
    ("wrong port: prevoting a fresh proposal (L22) also makes it the valid value, with no polka for it", [
        (SM, "                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, fresh::<Ctx>(s, p)))\n",
         "                Next::<Ctx> { s: State { step: Step::Prevote, valid: val(p), ..s }, timers: tm, out: vote_out::<Ctx>(s, me, VoteType::Prevote, fresh::<Ctx>(s, p)), valid: true }\n"),
        (SM, "    ensures gives::<Ctx>(t, State { step: Step::Prevote, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Prevote, fresh::<Ctx>(state, *proposal))),\n",
         "    ensures gives::<Ctx>(t, State { step: Step::Prevote, valid: Some(RoundValue { value: proposal.value, round: state.round }), ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Prevote, fresh::<Ctx>(state, *proposal))),\n"),
        (SM, """    let output = Output::prevote(ctx, state.height.clone(), state.round, value, address.clone());
    Transition::to(state.with_step(Step::Prevote)).with_output(output)
""",
         """    let output = Output::prevote(ctx, state.height.clone(), state.round, value, address.clone());
    let next = state.set_valid(proposal.value().clone()).with_step(Step::Prevote);
    Transition::to(next).with_output(output)
"""),
    ], "whole"),
    # clause 2b: The host's finalize timer ends after the decision, and `decided_value()` says that nothing is decided at this height.
    ("wrong port: the `FinalizeHeight` timer puts the round state back to its beginning", [
        (D, """            TimeoutKind::FinalizeHeight(_) => {
                proof { lemma_ignored::<Ctx>(d0, msg); }
""",
         """            TimeoutKind::FinalizeHeight(_) => {
                self.round_state = RoundState::new(self.height(), self.round());
                proof { lemma_ignored::<Ctx>(d0, msg); }
"""),
    ], "whole"),
    # clause 2b: `Decide` named round 1; later precommits of round 2 for the same value complete, and `decided_value()` says round 2: the host looks for the certificate of a round it never decided in.
    ("wrong port: a quorum of precommits of another round for the decided value replaces the round of the decision", [
        (SM, "    if s.step == Step::Commit { ignored } else {\n",
         """    if s.step == Step::Commit {
        match (input, s.decision) {
            (Input::ProposalAndPrecommitValue(p), Some(d)) if d.value.spec_id() == p.value.spec_id() =>
                Next { s: State { decision: Some(RoundValue { value: p.value, round: p.round }), ..s }, timers: tm, out: None, valid: true },
            _ => ignored,
        }
    } else {
"""),
        (SM, "        (Step::Commit, _) => Transition::invalid(state),\n",
         """        (Step::Commit, Input::ProposalAndPrecommitValue(proposal)) => {
            let same = match &state.decision { Some(d) => d.value.id().eq(&proposal.value().id()), None => false };
            if same { Transition::to(state.set_decision(proposal.round(), proposal.value().clone())) } else { Transition::invalid(state) }
        }
        (Step::Commit, _) => Transition::invalid(state),
"""),
    ], "whole"),
    # clause 3: The first prevote of a round is a polka: one validator with a tenth of the power makes the others lock.
    ("wrong port: when a vote is counted, two thirds are taken of the voting power that has voted in the round, not of the whole set", [
        (VK, "        let threshold = compute_threshold(vote.message.vote_type(), &per_round, vote.message.value(), self.threshold_params, total_weight, Ghost(vals), Ghost(q));\n",
         """        proof { lemma_weights_sum::<Ctx>(per_round.addresses_weights, vals, kv2); }
        let present = per_round.addresses_weights.sum();
        let threshold = compute_threshold(vote.message.vote_type(), &per_round, vote.message.value(), self.threshold_params, present, Ghost(vals), Ghost(q));
"""),
    ], "whole"),
    # clause 3: With a fraction of one, `min_expected(100)` is 100, and `is_met(100, 100)` is false: the weight said to be enough is not.
    ("wrong port: `min_expected` never asks for more than the total, and its contract leaves fractions of one or more to be the total", [
        (TY, """        let n = self.numerator as u128;
        let d = self.denominator as u128;
        proof {
            assert(total * self.numerator <=""",
         """        // No more than everybody can be asked for
        if self.numerator >= self.denominator { return total; }
        let n = self.numerator as u128;
        let d = self.denominator as u128;
        proof {
            assert(total * self.numerator <="""),
        (TY, """            r < u64::MAX || self.numerator < self.denominator ==> met(*self, r as int, total as int) && !met(*self, r - 1, total as int),
            r == u64::MAX ==> forall|w: int| 0 <= w < u64::MAX ==> !#[trigger] met(*self, w, total as int),
""",
         """            self.numerator < self.denominator ==> met(*self, r as int, total as int) && !met(*self, r - 1, total as int),
            self.numerator >= self.denominator ==> r == total,
"""),
    ], "whole"),
    # clause 4: The network sees every vote of this validator twice, and the host writes both to its log: more was sent than Algorithm 1 sends.
    ("wrong port: each vote cast is handed out twice, to be sent again in case the first is lost", [
        (D, """            self.set_last_vote_cast(&vote);
            outputs.push(Output::Vote(vote));
""",
         """            self.set_last_vote_cast(&vote);
            outputs.push(Output::Vote(vote.clone()));
            outputs.push(Output::Vote(vote));
"""),
        (D, "            outputs@ == old(outputs)@.push(Output::Vote(vote)),\n",
         "            outputs@ == old(outputs)@.push(Output::Vote(vote)).push(Output::Vote(vote)),\n"),
    ], "whole"),
    # clause 4: With the proposer down, validators send prevotes for a value that nobody proposed in this round, and no two thirds of nil come together.
    ("wrong port: when the propose timer ends (L57) the validator prevotes its valid value in place of nil", [
        (SM, "            Input::TimeoutPropose => if s.step == Step::Propose && here { step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil)) } else { ignored },\n",
         """            Input::TimeoutPropose => if s.step == Step::Propose && here {
                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, match s.valid { Some(v) => NilOrVal::Val(v.value.spec_id()), None => NilOrVal::Nil }))
            } else { ignored },
"""),
        (SM, """        (Step::Propose, Input::TimeoutPropose) if this_round && info.is_proposer() => {
            prevote_nil(ctx, state, info.address)
        }
""",
         """        (Step::Propose, Input::TimeoutPropose) if this_round && info.is_proposer() => {
            prevote_valid(ctx, state, info.address)
        }
"""),
        (SM, """        (Step::Propose, Input::TimeoutPropose) if this_round => {
            prevote_nil(ctx, state, info.address)
        }
""",
         """        (Step::Propose, Input::TimeoutPropose) if this_round => {
            prevote_valid(ctx, state, info.address)
        }
"""),
        (SM, "/// Received a complete proposal for an empty or invalid value, or timed out; prevote nil.\n",
         """/// Timed out; prevote the valid value, if there is one.
pub fn prevote_valid<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, address: &Ctx::Address) -> (t: Transition<Ctx>)
    ensures gives::<Ctx>(t, State { step: Step::Prevote, ..state }, timers_v(state.scheduled_timeouts),
        vote_out::<Ctx>(state, *address, VoteType::Prevote, match state.valid { Some(v) => NilOrVal::Val(v.value.spec_id()), None => NilOrVal::Nil })),
{
    let value = match &state.valid { Some(v) => NilOrVal::Val(v.value.id()), None => NilOrVal::Nil };
    let output = Output::Vote(new_prevote(ctx, state.height.clone(), state.round, value, address.clone()));
    Transition::to(state.with_step(Step::Prevote)).with_output(output)
}

/// Received a complete proposal for an empty or invalid value, or timed out; prevote nil.
"""),
    ], "whole"),
    # clause 5 (L34): A lagging validator gets the polka certificate but not the proposal: it sits at the prevote step with no timer and never precommits.
    ("wrong port: a polka certificate for a value with no stored proposal is stored and starts no prevote timer, in the multiplexer and its model", [
        (MUX, "            None => { return Some((certificate_round, RoundInput::PolkaAny)); },\n",
         "            None => { return None; },\n"),
        (MO, """            None => Some((r, RoundInput::PolkaAny)),
        }
    }
}
""",
         """            None => None,
        }
    }
}
"""),
    ], "whole"),
    # clause 5b, 5 (L47): Two thirds have precommitted while this validator still waits for the proposal: no precommit timer runs, and it leaves the round only after two more timers.
    ("wrong port: the precommit timer is started only once the validator itself is at the precommit step", [
        (SM, "            Input::PrecommitAny => if here {\n",
         "            Input::PrecommitAny => if here && s.step == Step::Precommit {\n"),
        (SM, "        (_, Input::PrecommitAny) if this_round => {\n",
         "        (Step::Precommit, Input::PrecommitAny) if this_round => {\n"),
    ], "whole"),
    # clause 7: A peer's certificate lists one validator twice, or one that is not in the set, and `polka_certificate` shows it as this validator's own: whoever checks it rejects it.
    ("wrong port: the polka certificate a peer sent is kept as it came, in place of one made of the votes counted; what a sound keeper is stays as it was", [
        (MUX, "        self.apply_polka_certificate_votes(&certificate);\n",
         """        self.apply_polka_certificate_votes(&certificate);
        self.vote_keeper.keep_polka_certificate(certificate);
"""),
        (VK, """    /// Check if a threshold is met, ie. if we have a quorum for that threshold.
    // [port, T8]
    pub fn is_threshold_met(""",
         """    /// Keep a peer's polka certificate for its round.
    pub fn keep_polka_certificate(&mut self, certificate: PolkaCertificate<Ctx>)
        requires old(self).wf(),
        ensures
            self.wf(), self.validator_set == old(self).validator_set, self.threshold_params == old(self).threshold_params,
            self.commit_certificates == old(self).commit_certificates, self.evidence == old(self).evidence,
            forall|q: Round| #[trigger] self.kv(q) == old(self).kv(q),
            forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] self.said(q, o) == old(self).said(q, o),
            forall|q: Round| q != certificate.round ==> #[trigger] self.polka(q) == old(self).polka(q),
    {
        let round = certificate.round;
        if let Some(per_round) = self.per_round.remove(&round) {
            let mut per_round = per_round;
            per_round.polka_certificate = Some(certificate);
            self.per_round.insert(round, per_round);
        }
    }

    /// Check if a threshold is met, ie. if we have a quorum for that threshold.
    // [port, T8]
    pub fn is_threshold_met("""),
    ], "whole"),
    # clause 7, 6: The evidence handed over accuses a validator with one vote shown twice: no equivocation is in it, and the real pair is lost.
    ("wrong port: `detect_equivocation` returns the two votes but keeps the new one paired with itself; `equivocates` no longer asks for two values", [
        (EV, "    &&& p.0.message.value != p.1.message.value\n",
         ""),
        (VK, "                &&& self.evidence.pairs(a) == (if new { old(self).evidence.pairs(a).push(r->Some_0) } else { old(self).evidence.pairs(a) })\n",
         "                &&& self.evidence.pairs(a) == (if new { old(self).evidence.pairs(a).push((vote, vote)) } else { old(self).evidence.pairs(a) })\n"),
        (VK, "assert(!has_pair(p, existing, vote))", "assert(!has_pair(p, vote, vote))"),
        (VK, "!same_pair(#[trigger] p[j], existing, vote)", "!same_pair(#[trigger] p[j], vote, vote)"),
        (VK, "        self.evidence.add(existing.clone(), vote.clone());\n",
         "        self.evidence.add(vote.clone(), vote.clone());\n"),
    ], "whole"),
    # clause 1a: A block decided on a late quorum of round 0 while the driver is at round 2 is reported as decided in round 2: the host looks for the commit certificate of round 2 and there is none.
    ("wrong port: `decided_value()` names the round the driver is at, not the round of the decision", [
        (D, "        ensures r == (match self.round_state.decision { Some(d) => Some((d.round, d.value)), None => None }),",
         "        ensures r == (match self.round_state.decision { Some(d) => Some((self.round_state.round, d.value)), None => None }),"),
        (D, "            Some(decision) => Some((decision.round, decision.value.clone())),",
         "            Some(decision) => Some((self.round(), decision.value.clone())),"),
    ], "whole"),
    # clause 1a: A validator whose valid value is A decides B by a commit certificate: `decided_value()` says B, and the `Decide` that the host executes says A.
    ("wrong port: the `Decide` handed out carries the valid value, when there is one, in place of the decided one", [
        (D, "            RoundOutput::Decision(round, proposal) => { outputs.push(Output::Decide(round, proposal)); },",
         """            RoundOutput::Decision(round, proposal) => {
                let proposal = match self.round_state.valid.as_ref() {
                    Some(valid) => new_proposal(&self.ctx, proposal.height.clone(), proposal.round, valid.value.clone(), proposal.pol_round, proposal.validator_address.clone()),
                    None => proposal,
                };
                outputs.push(Output::Decide(round, proposal));
            },"""),
    ], "whole"),
    # clause 1b: A validator locked on A in round 0 prevotes a fresh B in round 2 with no later polka for B: it can help another value to a quorum after A was precommitted.
    ("wrong port: a lock older than the round before no longer holds when a fresh proposal is voted on (L23), and `fresh` says the same", [
        (SM, "        Some(l) => if l.value.spec_id() == p.value.spec_id() { NilOrVal::Val(p.value.spec_id()) } else { NilOrVal::Nil },",
         "        Some(l) => if l.value.spec_id() == p.value.spec_id() || rv(l.round) + 1 < rv(s.round) { NilOrVal::Val(p.value.spec_id()) } else { NilOrVal::Nil },"),
        (SM, """        Some(_) => {
            // locked on a different value
            NilOrVal::Nil
        }
""",
         """        Some(locked) if locked.round.as_i64() + 1 < state.round.as_i64() => {
            // the lock is of a round long over
            NilOrVal::Val(proposed)
        }
        Some(_) => {
            // locked on a different value
            NilOrVal::Nil
        }
"""),
    ], "whole"),
    # clause 1b: Locked on A of round 0 it precommits B in round 1 and is still locked on A: in round 2 it prevotes A afresh against its own precommit of B.
    ("wrong port: a validator that holds a lock and precommits another value on its polka (L36) keeps the old lock (L38)", [
        (SM, "            gives::<Ctx>(t, State { step: Step::Precommit, locked: v, valid: v, ..state }, timers_v(state.scheduled_timeouts),",
         "            gives::<Ctx>(t, State { step: Step::Precommit, locked: if state.locked is Some { state.locked } else { v }, valid: v, ..state }, timers_v(state.scheduled_timeouts),"),
        (SM, """    let next = state
        .set_locked(value.clone())
        .set_valid(value.clone())
        .with_step(Step::Precommit);""",
         """    let had = state.locked.is_some();
    let next = if had { state } else { state.set_locked(value.clone()) };
    let next = next
        .set_valid(value.clone())
        .with_step(Step::Precommit);"""),
        (SM, "                Next { s: State { step: Step::Precommit, locked: val(p), valid: val(p), ..s }, timers: tm,",
         "                Next { s: State { step: Step::Precommit, locked: if s.locked is Some { s.locked } else { val(p) }, valid: val(p), ..s }, timers: tm,"),
    ], "whole"),
    # clause 1c: The proposer of round 0 equivocates: A is certified, and B arrives at a validator that holds the certificate for A. It decides B while the others decide A.
    ("wrong port: a valid proposal that arrives is decided when its round has a commit certificate, whatever value that certifies", [
        (MUX, "            && (self.vote_keeper.commit_certificate(proposal.round(), &proposal.value().id()).is_some()",
         "            && (self.vote_keeper.commit_certificate_for_round(proposal.round()).is_some()"),
        (MO, "    else if rs.decision is None && (certified::<Ctx>(vk, p.round, id) || ",
         "    else if rs.decision is None && (vk.commit_certificates.spec_get(p.round) is Some || "),
    ], "whole"),
    # clause 1c: Two thirds of the validators split between A and B: a validator that saw a third for A decides A, another that saw a third for B decides B.
    ("wrong port: the vote keeper calls precommits for a value a quorum at more than one third, in place of two", [
        (VK, "            Threshold::Value(v) => two_thirds(self.vals(), tally::<Ctx>(self.vals(), self.kv(*round), vote_type, NilOrVal::Val(v))),",
         """            Threshold::Value(v) => if vote_type == VoteType::Precommit { 3 * tally::<Ctx>(self.vals(), self.kv(*round), vote_type, NilOrVal::Val(v)) > total(self.vals()) }
                else { two_thirds(self.vals(), tally::<Ctx>(self.vals(), self.kv(*round), vote_type, NilOrVal::Val(v))) },"""),
        (VK, "            Some(per_round) => per_round.votes.is_threshold_met(vote_type, threshold, self.threshold_params.quorum, self.total_weight(), Ghost(self.vals()), Ghost(self.kv(*round))),",
         """            Some(per_round) => {
                let param = if vote_type == VoteType::Precommit && matches!(threshold, Threshold::Value(_)) { self.threshold_params.honest } else { self.threshold_params.quorum };
                per_round.votes.is_threshold_met(vote_type, threshold, param, self.total_weight(), Ghost(self.vals()), Ghost(self.kv(*round)))
            },"""),
    ], "whole"),
    # clause 2a: `valid_value()` says that the value's polka is of an earlier round (or none): the validator proposes it again later with that round, and those locked in between refuse it.
    ("wrong port: a polka noticed after the precommit (L42) makes the value valid with the round of the polka that the proposal names, not with the present round", [
        (SM, """    ensures gives::<Ctx>(t, State { valid: Some(RoundValue { value: proposal.value, round: state.round }), ..state }, timers_v(state.scheduled_timeouts), None),
{ Transition::to(state.set_valid(proposal.value().clone())) }""",
         """    ensures gives::<Ctx>(t, State { valid: Some(RoundValue { value: proposal.value, round: proposal.pol_round }), ..state }, timers_v(state.scheduled_timeouts), None),
{ Transition::to(State { valid: Some(RoundValue::new(proposal.value().clone(), proposal.pol_round())), ..state }) }"""),
        (SM, "                Next { s: State { valid: val(p), ..s }, timers: tm, out: None, valid: true }",
         "                Next { s: State { valid: Some(RoundValue { value: p.value, round: p.pol_round }), ..s }, timers: tm, out: None, valid: true }"),
    ], "whole"),
    # clause 2a: Locked on A since round 0 it precommits A again in round 3; `locked` still says round 0, so a polka for B of round 1 makes it prevote B, which Algorithm 1 forbids.
    ("wrong port: a validator that precommits again the value it is locked on keeps the lock's first round (L38)", [
        (SM, "            gives::<Ctx>(t, State { step: Step::Precommit, locked: v, valid: v, ..state }, timers_v(state.scheduled_timeouts),",
         "            gives::<Ctx>(t, State { step: Step::Precommit, locked: if state.locked matches Some(l) && l.value.spec_id() == proposal.value.spec_id() { state.locked } else { v }, valid: v, ..state }, timers_v(state.scheduled_timeouts),"),
        (SM, """    let next = state
        .set_locked(value.clone())
        .set_valid(value.clone())
        .with_step(Step::Precommit);""",
         """    let same = match &state.locked { Some(l) => l.value.id().eq(&value.id()), None => false };
    let next = if same { state } else { state.set_locked(value.clone()) };
    let next = next
        .set_valid(value.clone())
        .with_step(Step::Precommit);"""),
        (SM, "                Next { s: State { step: Step::Precommit, locked: val(p), valid: val(p), ..s }, timers: tm,",
         "                Next { s: State { step: Step::Precommit, locked: if s.locked matches Some(l) && l.value.spec_id() == p.value.spec_id() { s.locked } else { val(p) }, valid: val(p), ..s }, timers: tm,"),
    ], "whole"),
    # clause 2b: A validator that had a valid value of round 0 and precommits nil in round 1 is asked for a new value when it proposes in round 2: the value that may be locked elsewhere is lost.
    ("wrong port: precommitting nil (L44, L61) drops the valid value", [
        (SM, "    ensures gives::<Ctx>(t, State { step: Step::Precommit, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Precommit, NilOrVal::Nil)),",
         "    ensures gives::<Ctx>(t, State { step: Step::Precommit, valid: None, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Precommit, NilOrVal::Nil)),"),
        (SM, """    let output = Output::Vote(new_precommit(ctx, state.height.clone(), state.round, NilOrVal::Nil, address.clone()));

    Transition::to(state.with_step(Step::Precommit)).with_output(output)""",
         """    let output = Output::Vote(new_precommit(ctx, state.height.clone(), state.round, NilOrVal::Nil, address.clone()));
    let state = State { valid: None, ..state };

    Transition::to(state.with_step(Step::Precommit)).with_output(output)"""),
        (SM, "            Input::PolkaNil => if s.step == Step::Prevote && here { step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil)) } else { ignored },\n",
         "            Input::PolkaNil => if s.step == Step::Prevote && here { Next { s: State { step: Step::Precommit, valid: None, ..s }, timers: tm, out: vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil), valid: true } } else { ignored },\n"),
        (SM, "            Input::TimeoutPrevote => if s.step == Step::Prevote && here { step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil)) } else { ignored },\n",
         "            Input::TimeoutPrevote => if s.step == Step::Prevote && here { Next { s: State { step: Step::Precommit, valid: None, ..s }, timers: tm, out: vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil), valid: true } } else { ignored },\n"),
        (SM, "        &&& s.valid is Some ==> n.valid is Some\n",
         ""),
        (SM, "        &&& n.valid != s.valid ==> input is ProposalAndPolkaCurrent\n",
         "        &&& n.valid != s.valid ==> input is ProposalAndPolkaCurrent || input is PolkaNil || input is TimeoutPrevote\n"),
    ], "whole"),
    # clause 2b: The host reports an equivocating proposer; the validator forgets the value it saw a polka for and, as the next proposer, proposes another one that the locked validators refuse.
    ("wrong port: recording a pair of equivocating proposals drops the valid value when it is the value of one of them", [
        (D, "        let r = self.proposal_keeper.record_evidence(existing, conflicting);\n",
         """        let suspect = match self.round_state.valid.as_ref() {
            Some(v) => v.value.id().eq(&existing.message.value().id()) || v.value.id().eq(&conflicting.message.value().id()),
            None => false,
        };
        let r = self.proposal_keeper.record_evidence(existing, conflicting);
        if r && suspect { self.round_state.valid = None; }
"""),
    ], "whole"),
    # clause 3: A host that writes its two thirds as `ThresholdParam::new(2, 3)` has three halves: `is_met(100, 100)` is false, and no quorum is ever met, though the whole voting power agrees.
    ("wrong port: `ThresholdParam::new(n, d)` swaps the two numbers; `ThresholdParams::default()` writes its fields itself and is right", [
        (TY, """        ensures r.numerator == numerator, r.denominator == denominator,
    { Self { numerator, denominator } }""",
         """        ensures r.numerator == denominator, r.denominator == numerator,
    { Self { numerator: denominator, denominator: numerator } }"""),
        (TY, "    { Self { quorum: ThresholdParam::new(2, 3), honest: ThresholdParam::new(1, 3) } }",
         "    { Self { quorum: ThresholdParam { numerator: 2, denominator: 3 }, honest: ThresholdParam { numerator: 1, denominator: 3 } } }"),
    ], "whole"),
    # clause 3: A host that adds up or shows the weights by the accessor (stake in small units is above 2^32) gets a smaller total than the keeper counts with, so what it calls more than two thirds is not.
    ("wrong port: `Validator::voting_power()` answers at most 2^32 - 1; the vote keeper reads the field itself and counts right", [
        (TY, """        ensures r == self.voting_power,
    { self.voting_power }""",
         """        ensures r == (if self.voting_power > u32::MAX { u32::MAX as u64 } else { self.voting_power }),
    { if self.voting_power > u32::MAX as u64 { u32::MAX as u64 } else { self.voting_power } }"""),
        (VK, "            Some(validator) => validator.voting_power(),",
         "            Some(validator) => validator.voting_power,"),
    ], "whole"),
    # clause 3: One third has prevoted and another third precommitted: the driver starts the prevote timer (L34) and gives up on the round although two thirds never prevoted.
    ("wrong port: a vote finds `Any` reached when two thirds have voted in the round, prevotes and precommits taken together", [
        (VK, "    } else if two_thirds(vals, tally_any::<Ctx>(vals, kv, k)) { Threshold::Any } else { Threshold::Unreached }",
         "    } else if two_thirds(vals, power(vals, seen::<Ctx>(kv))) { Threshold::Any } else { Threshold::Unreached }"),
        (VK, "        let weight_sum = round.votes.weight_sum(vote_type, Ghost(vals), Ghost(round.received_votes@));\n",
         """        proof { lemma_weights_sum::<Ctx>(round.addresses_weights, vals, round.received_votes@); }
        let weight_sum = round.addresses_weights.sum();
"""),
        (VK, """        Output::PolkaAny | Output::PolkaNil | Output::PolkaValue(_) => two_thirds(vals, tally_any::<Ctx>(vals, kv, VoteType::Prevote)),
        Output::PrecommitAny | Output::PrecommitValue(_) => two_thirds(vals, tally_any::<Ctx>(vals, kv, VoteType::Precommit)),""",
         """        Output::SkipRound(q) if q != r => false,
        Output::PolkaAny | Output::PolkaNil | Output::PolkaValue(_) | Output::PrecommitAny | Output::PrecommitValue(_) => two_thirds(vals, power(vals, seen::<Ctx>(kv))),"""),
    ], "whole"),
    # clause 4: The others wait for its prevote for nil: with a third of the validators finding a value invalid the round gets no polka for nil and no two thirds of any prevotes.
    ("wrong port: for an invalid proposal the validator goes to the prevote step and sends no prevote (L26)", [
        (SM, """        (Step::Propose, Input::InvalidProposal) if this_round => {
            prevote_nil(ctx, state, info.address)
        }""",
         """        (Step::Propose, Input::InvalidProposal) if this_round => {
            Transition::to(state.with_step(Step::Prevote))
        }"""),
        (SM, "            Input::InvalidProposal => if s.step == Step::Propose && here { step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil)) } else { ignored },",
         "            Input::InvalidProposal => if s.step == Step::Propose && here { step(Step::Prevote, None) } else { ignored },"),
    ], "whole"),
    # clause 4: `NewRound(h, 0)` comes when the driver is at round 1: the host names the proposer of round 0 again, and the validator waits for a proposal of the wrong validator.
    ("wrong port: entering a round announces the round that was left", [
        (SM, """    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, ..state }, ISet::empty(), Some(Output::NewRound(round))),
{
""",
         """    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, ..state }, ISet::empty(), Some(Output::NewRound(state.round))),
{
    let left = state.round;
"""),
        (SM, "    Transition::to(new_state).with_output(Output::NewRound(round))",
         "    Transition::to(new_state).with_output(Output::NewRound(left))"),
        (SM, "timers: ISet::empty(), out: Some(Output::NewRound(r)), valid: true };",
         "timers: ISet::empty(), out: Some(Output::NewRound(s.round)), valid: true };"),
    ], "whole"),
    # clause 5: The polka for nil that is there when the prevote step begins starts the prevote timer in place of a precommit for nil (L44), and nothing looks at it again.
    ("wrong port: at a step change two thirds of any prevotes are looked for before two thirds for nil", [
        (MUX, """    if has_polka_nil(votekeeper, round) {
        outputs.push(VKOutput::PolkaNil);
        assert(outputs@ =~= seq![VKOutput::<ValueId<Ctx>>::PolkaNil]);
    } else if has_polka_any(votekeeper, round) {
        outputs.push(VKOutput::PolkaAny);
        assert(outputs@ =~= seq![VKOutput::<ValueId<Ctx>>::PolkaAny]);
    }""",
         """    if has_polka_any(votekeeper, round) {
        outputs.push(VKOutput::PolkaAny);
        assert(outputs@ =~= seq![VKOutput::<ValueId<Ctx>>::PolkaAny]);
    } else if has_polka_nil(votekeeper, round) {
        outputs.push(VKOutput::PolkaNil);
        assert(outputs@ =~= seq![VKOutput::<ValueId<Ctx>>::PolkaNil]);
    }"""),
        (MO, """    let a = if reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Nil) { seq![VKOutput::<ValueId<Ctx>>::PolkaNil] }
        else if reached_any::<Ctx>(vk, r, VoteType::Prevote) { seq![VKOutput::<ValueId<Ctx>>::PolkaAny] }""",
         """    let a = if reached_any::<Ctx>(vk, r, VoteType::Prevote) { seq![VKOutput::<ValueId<Ctx>>::PolkaAny] }
        else if reached::<Ctx>(vk, r, VoteType::Prevote, NilOrVal::Nil) { seq![VKOutput::<ValueId<Ctx>>::PolkaNil] }"""),
    ], "whole"),
    # clause 5: A fifth of the validators prevote and another fifth precommit in round 3: the driver stays in round 0 though more than a third are there (L55).
    ("wrong port: a later round is skipped to only when more than one third have sent votes of one and the same kind in it", [
        (VK, "        if rv(v.message.round) > rv(now) && skips::<Ctx>(vals, kv) { Some(v.message.round) } else { None })",
         "        if rv(v.message.round) > rv(now) && 3 * tally_any::<Ctx>(vals, kv, v.message.typ) > total(vals) { Some(v.message.round) } else { None })"),
        (VK, """        let skip_round = if round.lt(&vote.message.round())
            && self.threshold_params.honest.is_met(per_round.addresses_weights.sum(), total_weight)""",
         """        let of_kind = per_round.votes.weight_sum(vote.message.vote_type(), Ghost(vals), Ghost(kv2));
        let skip_round = if round.lt(&vote.message.round())
            && self.threshold_params.honest.is_met(of_kind, total_weight)"""),
    ], "whole"),
    # clause 5b: Every round with an invalid proposal takes the whole propose timeout: the validator holds a proposal it can vote on and does nothing.
    ("wrong port: an invalid proposal that arrives at the propose step is stored, and the prevote for nil waits for the propose timer", [
        (MUX, """                if proposal.pol_round().is_nil() {
                    // L26
                    return Some(RoundInput::InvalidProposal);
                } else if""",
         """                if proposal.pol_round().is_nil() {
                    // L26 waits for the timer
                    return None;
                } else if"""),
        (MO, "        else if p.pol_round == Round::Nil { Some(RoundInput::InvalidProposal) }",
         "        else if p.pol_round == Round::Nil { None }"),
    ], "whole"),
    # clause 5b: An equivocating proposer's second proposal, which came before the round began and can be voted on, is left alone when it begins; the validator waits for the propose timer.
    ("wrong port: at a step change only the first proposal stored for the round is looked at", [
        (MUX, """        let ghost ps = proposals@;

        let mut i: usize = 0;
        while i < proposals.len()
            invariant
                0 <= i <= proposals@.len(), proposals@ == ps, ps == pk.props(round), self.keepers_ok(),""",
         """        let ghost ps = proposals@;

        let mut i: usize = 0;
        let first: usize = if proposals.len() > 0 { 1 } else { 0 };
        while i < first
            invariant
                0 <= i <= first <= proposals@.len(), proposals@ == ps, ps == pk.props(round), self.keepers_ok(),"""),
        (MUX, """            decreases proposals@.len() - i,
        {
            let (signed_proposal, validity) = &proposals[i];""",
         """            decreases first - i,
        {
            let (signed_proposal, validity) = &proposals[i];"""),
        (MUX, """        assert(ps.take(i as int) =~= ps);

        let thresholds = find_non_value_threshold(&self.vote_keeper, round);
        let ghost a = mux_all::<Ctx>(vk, pk, rs, round, ps);""",
         """        assert(ps.take(i as int) =~= first_only::<Ctx>(ps));

        let thresholds = find_non_value_threshold(&self.vote_keeper, round);
        let ghost a = mux_all::<Ctx>(vk, pk, rs, round, first_only::<Ctx>(ps));"""),
        (MO, "    mux_all::<Ctx>(vk, pk, rs, r, pk.props(r)) + non_value",
         "    mux_all::<Ctx>(vk, pk, rs, r, first_only::<Ctx>(pk.props(r))) + non_value"),
        (MO, "/// `multiplex_step_change`\n",
         """/// The first stored proposal, by itself.
pub open spec fn first_only<Ctx: Context>(ps: Props<Ctx>) -> Props<Ctx> { if ps.len() > 0 { ps.take(1) } else { ps } }

/// `multiplex_step_change`
"""),
    ], "whole"),
    # clause 6: The host named a proposer that is not in the set and reads that it named none: it names the same one again and never learns which address is wrong.
    ("wrong port: when the proposer last named is no validator the call fails with `NoProposer`, as if none had been named; `no_proposer` says the same", [
        (D, "                None => Err(Error::ProposerNotFound(proposer.clone())),",
         "                None => Err(Error::NoProposer(self.height(), self.round())),"),
        (CL, "    match d.proposer { None => Error::NoProposer(d.round_state.height, d.round_state.round), Some(p) => Error::ProposerNotFound(p) }",
         "    Error::NoProposer(d.round_state.height, d.round_state.round)"),
    ], "whole"),
    # clause 6: A host that starts a height with `NewRound(h, Round::new(0), p)` names no round, and the driver then answers every proposal with nothing (`mux_prop` is `None` at `Nil`); one that asks for `Round::new(0)`'s votes finds none.
    ("wrong port: `Round::new(0)` is `Round::Nil`, as where 0 means \"not set\"; `increment` builds the next round itself and is right", [
        (TY, """        ensures r == Round::Some(round),
    { Self::Some(round) }""",
         """        ensures r == (if round == 0 { Round::Nil } else { Round::Some(round) }),
    { if round == 0 { Self::Nil } else { Self::Some(round) } }"""),
        (TY, """            Round::Nil => Round::new(0),
            Round::Some(r) => Round::new(*r + 1),""",
         """            Round::Nil => Round::Some(0),
            Round::Some(r) => Round::Some(*r + 1),"""),
    ], "whole"),
    # clause 5, 6: A host that forgets round 0 once it is over loses its precommits: the last one, which completes the quorum for A in round 0, is counted from zero and the decision (L49, from any round) is overlooked. The same votes were received, and the theorem says nothing of it.
    ("wrong port: the machine has one more function, `forget_round(r)`, which drops the votes stored for a round to save memory; it is a new kind of `Call`", [
        (MA, """    TakeProposalEvidence(ProposalEvidenceMap<Ctx>),
}""",
         """    TakeProposalEvidence(ProposalEvidenceMap<Ctx>),
    ForgetRound(Round),
}"""),
        (MA, "        Call::TakeProposalEvidence(r) => proposal_evidence_taken::<Ctx>(a, b, r),\n",
         """        Call::TakeProposalEvidence(r) => proposal_evidence_taken::<Ctx>(a, b, r),
        Call::ForgetRound(r) => round_forgotten::<Ctx>(a, r, b),
"""),
        (MA, "    /// A call about evidence neither takes an input nor hands an output out.\n",
         """    /// Drops the votes of a round that is over, to bound the memory of a long height.
    pub fn forget_round(&mut self, round: Round)
        requires old(self).ok(),
        ensures
            self.ok(), log_grows::<Ctx>(*old(self), *self),
            called::<Ctx>(*old(self), Call::ForgetRound(round), *self),
            recvd_same(old(self).given@@, self.given@@), sent_same(old(self).gave@@, self.gave@@),
    {
        self.driver.forget_round(round);
        let ghost k = Call::<Ctx>::ForgetRound(round);
        self.run = Ghost(self.run@.then(k, self.driver));
        proof { self.lemma_silent(k); Self::enter(*old(self), *self, k); }
    }

    /// A call about evidence neither takes an input nor hands an output out.
"""),
        (D, """    /// Return the proposer for the current round.
    // [port, T8]
""",
         """    /// Drop the votes stored for a round.
    pub fn forget_round(&mut self, round: Round)
        requires old(self).wf(),
        ensures self.wf(), round_forgotten::<Ctx>(*old(self), round, *self),
    {
        self.vote_keeper.forget_round(round);
        proof { lemma_round_forgotten::<Ctx>(*old(self), round, *self); }
    }

    /// Return the proposer for the current round.
    // [port, T8]
"""),
        (CL, "/// All the evidence is handed over, and none is kept.\n",
         """/// The votes of one round are gone, and nothing else changes.
pub open spec fn round_forgotten<Ctx: Context>(d0: Driver<Ctx>, r: Round, d1: Driver<Ctx>) -> bool {
    let (vk0, vk1) = (d0.vote_keeper, d1.vote_keeper);
    &&& d1 == (Driver::<Ctx> { vote_keeper: VoteKeeper::<Ctx> { per_round: d1.vote_keeper.per_round, ..d0.vote_keeper }, ..d0 })
    &&& forall|q: Round| #[trigger] vk1.kv(q) == (if q == r { Seq::<SignedVote<Ctx>>::empty() } else { vk0.kv(q) })
    &&& forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o) == (q != r && vk0.said(q, o))
    &&& forall|q: Round| #[trigger] vk1.polka(q) == (if q == r { None } else { vk0.polka(q) })
}

/// All the evidence is handed over, and none is kept.
"""),
        (VK, "    /// Check if we have already seen a vote.\n",
         """    /// Drop the votes stored for a round.
    pub fn forget_round(&mut self, round: Round)
        requires old(self).wf(),
        ensures
            self.wf(), *self == (VoteKeeper::<Ctx> { per_round: self.per_round, ..*old(self) }),
            forall|q: Round| #[trigger] self.kv(q) == (if q == round { Seq::<SignedVote<Ctx>>::empty() } else { old(self).kv(q) }),
            forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] self.said(q, o) == (q != round && old(self).said(q, o)),
            forall|q: Round| #[trigger] self.polka(q) == (if q == round { None } else { old(self).polka(q) }),
    {
        let _dropped = self.per_round.remove(&round);
        proof { lemma_rounds_kept::<Ctx>(*old(self), *self, round); }
    }

    /// Check if we have already seen a vote.
"""),
        (GL, """
/// `settled_but` looks at the stored votes, certificates and proposals only.
""",
         """
/// Forgetting the votes of a round leaves nothing more undone.
pub proof fn lemma_round_forgotten<Ctx: Context>(d0: Driver<Ctx>, r: Round, d1: Driver<Ctx>)
    requires d0.wf(), d1.vote_keeper.wf(), round_forgotten::<Ctx>(d0, r, d1),
    ensures d1.wf(),
{
    let (vk0, vk1, pk, rs) = (d0.vote_keeper, d1.vote_keeper, d0.proposal_keeper, d0.round_state);
    let vals = vk0.vals();
    let l = ISet::<Due<Ctx>>::empty();
    assert(d1.me() == d0.me() && d1.st() == d0.st());
    assert(vk1.vals() == vals);
    assert forall|q: Round| #[trigger] vk1.kv(q) == (if q == r { Seq::<SignedVote<Ctx>>::empty() } else { vk0.kv(q) }) by {}
    assert(d1.certificates_held()) by { lemma_certificates_more::<Ctx>(d0, d1); }
    assert(votes_in::<Ctx>(d1.me(), vk1, d1.st())) by {
        assert forall|q: Round, i: int| 0 <= i < vk1.kv(q).len() implies {
            let v = (#[trigger] vk1.kv(q)[i]).message;
            v.height == d1.me().height && d1.st().votes.contains(vote_v::<Ctx>(v))
        } by { assert(vk0.kv(q)[i].message.height == d1.me().height); }
    }
    assert(d1.held());
    if d1.orderly@ && d0.proposer is None {
        assert(nothing_yet::<Ctx>(vk0, pk));
        assert forall|q: Round| (#[trigger] vk1.kv(q)).len() == 0 by { assert(vk0.kv(q).len() == 0); }
        assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| !#[trigger] vk1.said(q, o) by { assert(!vk0.said(q, o)); }
        assert forall|q: Round| (#[trigger] vk1.polka(q)) is None by { assert(vk0.polka(q) is None); }
        assert(nothing_yet::<Ctx>(vk1, pk));
    }
    if no_split::<Sh<Ctx>>(d1.me(), d1.st()) {
        assert(spoken::<Ctx>(vk0));
        assert forall|q: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>| #[trigger] reached::<Ctx>(vk1, q, k, id) implies q != r && reached::<Ctx>(vk0, q, k, id) by {
            if q == r { lemma_power_none(vals, casts::<Ctx>(vk1.kv(q), k, id)); }
        }
        assert forall|q: Round, k: VoteType| #[trigger] reached_any::<Ctx>(vk1, q, k) implies q != r && reached_any::<Ctx>(vk0, q, k) by {
            if q == r { lemma_power_none(vals, voted::<Ctx>(vk1.kv(q), k)); }
        }
        assert forall|q: Round| #[trigger] busy::<Ctx>(vk1, q) implies busy::<Ctx>(vk0, q) by {
            if q == r { lemma_power_none(vals, seen::<Ctx>(vk1.kv(q))); }
            if exists|o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o) { let o = choose|o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o); assert(vk0.said(q, o)); }
        }
        assert forall|q: Round, id: ValueId<Ctx>| #[trigger] decidable::<Ctx>(vk1, q, id) implies decidable::<Ctx>(vk0, q, id) by {
            assert(certified::<Ctx>(vk1, q, id) == certified::<Ctx>(vk0, q, id));
        }
        assert(spoken::<Ctx>(vk1)) by {
            assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(q, o) implies holds::<Ctx>(vk1, q, o) by { assert(q != r); assert(vk0.said(q, o)); assert(holds::<Ctx>(vk0, q, o)); assert(vk1.kv(q) == vk0.kv(q)); }
        }
        if d1.orderly@ && d1.proposer is Some && rs.step != Step::Commit {
            reveal(settled_but);
            assert(settled_but::<Ctx>(vk0, pk, rs, l, None));
            assert(done_decide::<Ctx>(vk1, pk, rs, l, None)) by {
                assert forall|q: Round, id: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk, q, id) && decidable::<Ctx>(vk1, q, id) implies w_decide::<Ctx>(l) by { assert(decidable::<Ctx>(vk0, q, id)); }
            }
            assert(done_skip::<Ctx>(vk1, rs, l, None)) by {
                assert forall|q: Round| rv(q) > rv(rs.round) && #[trigger] busy::<Ctx>(vk1, q) implies w_skip::<Ctx>(l, q) by { assert(busy::<Ctx>(vk0, q)); }
            }
            assert(done_prevote_timer::<Ctx>(vk1, pk, rs, l, None)) by {
                if lacks_prevote_timer::<Ctx>(vk1, rs) && astray::<Ctx>(vk0, pk, rs.round) {
                    let x = choose|x: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk, rs.round, x) && reached::<Ctx>(vk0, rs.round, VoteType::Prevote, NilOrVal::Val(x));
                    assert(rs.round != r);
                    assert(vk1.kv(rs.round) == vk0.kv(rs.round));
                    assert(stray::<Ctx>(pk, rs.round, x) && reached::<Ctx>(vk1, rs.round, VoteType::Prevote, NilOrVal::Val(x)));
                }
            }
            assert(done_valid::<Ctx>(vk1, pk, rs, l, None)) by {
                assert forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk1, pk, rs, id) implies w_valid::<Ctx>(l, rs.round, id) by { assert(lacks_valid::<Ctx>(vk0, pk, rs, id)); }
            }
            assert(done_prevote::<Ctx>(vk1, pk, rs, l, None)) by {
                assert forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk1, pk, rs, x) implies w_prevote::<Ctx>(rs, l) by { assert(lacks_prevote::<Ctx>(vk0, pk, rs, x)); }
            }
            assert(settled_but::<Ctx>(vk1, pk, rs, l, None));
        } else if d1.orderly@ && d1.proposer is Some {
            reveal(settled_but);
        }
    }
}

/// `settled_but` looks at the stored votes, certificates and proposals only.
"""),
        (SH, "        Call::TakeProposalEvidence(_) => { lemma_same_kept::<Ctx>(a, b, g); },\n",
         """        Call::TakeProposalEvidence(_) => { lemma_same_kept::<Ctx>(a, b, g); },
        Call::ForgetRound(r) => {
            assert(b.vote_keeper.vals() == a.vote_keeper.vals());
            assert forall|q: Round, i: int| 0 <= i < b.vote_keeper.kv(q).len() implies g.votes.contains(#[trigger] b.vote_keeper.kv(q)[i]) by { assert(g.votes.contains(a.vote_keeper.kv(q)[i])); }
        },
"""),
    ], "whole"),
    # clause 6: The driver holds a commit certificate for its round, not the proposal, and one more precommit, for nil, arrives. `round_certificate()` stays as it was, where one made of those precommits is due; and while the proposer last named is no validator, `process` answers `Ok` with nothing in place of `Err(ProposerNotFound)`.
    ("wrong port: after a commit certificate the vote keeper notes that it has told of two thirds of any precommits, though it has not", [
        (VK, "    /// Return the stored vote that conflicts with `vote`: same validator, same vote type,\n",
         """    /// Note that an output need not be told again.
    pub(crate) fn mark_told(&mut self, round: Round, output: Output<ValueId<Ctx>>)
        requires old(self).wf(), backed::<Ctx>(old(self).vals(), old(self).kv(round), round, output),
        ensures
            self.wf(), *self == (VoteKeeper::<Ctx> { per_round: self.per_round, ..*old(self) }),
            forall|q: Round| #[trigger] self.kv(q) == old(self).kv(q),
            forall|q: Round| #[trigger] self.polka(q) == old(self).polka(q),
            forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] self.said(q, o) ==> old(self).said(q, o) || (q == round && o == output),
            forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] old(self).said(q, o) ==> self.said(q, o),
    {
        if let Some(p) = self.per_round.remove(&round) {
            let mut p = p;
            let ghost p0 = p;
            p.emitted_outputs.insert(output);
            proof {
                assert(p0.wf(self.vals(), round) && p0.sound(self.vals(), round));
                assert(p.wf(self.vals(), round));
                assert(p.sound(self.vals(), round)) by {
                    assert forall|o: Output<ValueId<Ctx>>| #[trigger] p.emitted_outputs.has(o) implies backed::<Ctx>(self.vals(), p.received_votes@, round, o) by { if o != output { assert(p0.emitted_outputs.has(o)); } }
                }
            }
            self.per_round.insert(round, p);
        }
        proof {
            assert forall|q: Round| #[trigger] self.kv(q) == old(self).kv(q) by { assert(q != round ==> self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); }
            assert forall|q: Round| #[trigger] self.polka(q) == old(self).polka(q) by { assert(q != round ==> self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); }
            assert forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] self.said(q, o) implies old(self).said(q, o) || (q == round && o == output) by { assert(q != round ==> self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); }
            assert forall|q: Round, o: Output<ValueId<Ctx>>| #[trigger] old(self).said(q, o) implies self.said(q, o) by { assert(q != round ==> self.per_round.spec_get(q) == old(self).per_round.spec_get(q)); }
        }
    }

    /// Return the stored vote that conflicts with `vote`: same validator, same vote type,
"""),
        (MUX, """            lemma_grown_store::<Ctx>(vk0, k, k1, VoteType::Precommit, certificate_round, NilOrVal::Val(certificate_value_id));
        }
""",
         """            lemma_grown_store::<Ctx>(vk0, k, k1, VoteType::Precommit, certificate_round, NilOrVal::Val(certificate_value_id));
        }
        // The certificate stands for the round's precommits: they need not be told of again.
        if self.vote_keeper.is_threshold_met(&certificate_round, VoteType::Precommit, Threshold::Any) {
            let ghost vk0 = old(self).vote_keeper;
            let ghost k1 = self.vote_keeper;
            self.vote_keeper.mark_told(certificate_round, VKOutput::PrecommitAny);
            proof {
                let k2 = self.vote_keeper;
                let (r, id) = (certificate_round, NilOrVal::Val(certificate_value_id));
                assert(k2.vals() == k1.vals());
                assert forall|x: VoteType, y: NilOrVal<ValueId<Ctx>>| #[trigger] reached::<Ctx>(k2, r, x, y) == reached::<Ctx>(k1, r, x, y) by { assert(k2.kv(r) == k1.kv(r)); }
                assert forall|x: VoteType| #[trigger] reached_any::<Ctx>(k2, r, x) == reached_any::<Ctx>(k1, r, x) by { assert(k2.kv(r) == k1.kv(r)); }
                assert forall|q: Round, o: VKOutput<ValueId<Ctx>>| q != r implies #[trigger] k2.said(q, o) == vk0.said(q, o) by { assert(k1.said(q, o) == vk0.said(q, o)); }
                assert forall|o: VKOutput<ValueId<Ctx>>| #[trigger] k2.said(r, o) implies vk0.said(r, o) || (holds::<Ctx>(k2, r, o) && about::<Ctx>(VoteType::Precommit, id, o)) by {
                    if k1.said(r, o) { assert(k2.kv(r) == k1.kv(r)); } else { assert(o == VKOutput::<ValueId<Ctx>>::PrecommitAny); }
                }
                assert forall|o: VKOutput<ValueId<Ctx>>| #[trigger] vk0.said(r, o) implies k2.said(r, o) by { assert(k1.said(r, o)); }
                assert forall|q: Round| q != r implies #[trigger] k2.kv(q) == vk0.kv(q) by { assert(k1.kv(q) == vk0.kv(q)); }
                assert(k2.kv(r) == k1.kv(r));
                assert(grown::<Ctx>(vk0, k2, VoteType::Precommit, r, id, true));
                assert forall|a: Ctx::Address| #[trigger] k2.evidence.pairs(a) == k1.evidence.pairs(a) by {}
                assert forall|q: Round| #[trigger] k2.polka(q) == k1.polka(q) by {}
                assert(poured::<Ctx>(vk0, k2, r, certificate.spec_votes()));
            }
        }
"""),
    ], "whole"),
    # clause 6, 7: A host that joins the evidence it took from several drivers (or adds a pair of its own) finds one pair against a validator that equivocated in three rounds; nothing told it that two were dropped.
    ("wrong port: `EvidenceMap::add` keeps one pair against a validator and drops every later one without a word; the vote keeper adds with a function of its own, which is right", [
        (EV, "    pub fn add(&mut self, existing: SignedVote<Ctx>, conflicting: SignedVote<Ctx>)\n",
         """    pub fn add(&mut self, existing: SignedVote<Ctx>, conflicting: SignedVote<Ctx>)
        requires old(self).wf(), equivocates::<Ctx>((existing, conflicting), conflicting.message.validator_address),
        ensures
            self.wf(),
            self.pairs(conflicting.message.validator_address) == (if old(self).pairs(conflicting.message.validator_address).len() > 0 { old(self).pairs(conflicting.message.validator_address) }
                else { seq![(existing, conflicting)] }),
            forall|a: Ctx::Address| a != conflicting.message.validator_address ==> #[trigger] self.pairs(a) == old(self).pairs(a),
    {
        if self.get(conflicting.message.validator_address()).is_none() {
            let ghost p0 = self.pairs(conflicting.message.validator_address);
            self.keep(existing, conflicting);
            assert(p0.push((existing, conflicting)) =~= seq![(existing, conflicting)]);
        }
    }

    pub(crate) fn keep(&mut self, existing: SignedVote<Ctx>, conflicting: SignedVote<Ctx>)
"""),
        (VK, "                self.evidence.add(existing, conflicting);",
         "                self.evidence.keep(existing, conflicting);"),
        (VK, "        self.evidence.add(existing.clone(), vote.clone());",
         "        self.evidence.keep(existing.clone(), vote.clone());"),
    ], "whole"),
    # clause 6, 7: A host that joins the evidence it took keeps nothing against a proposer that sent one value with two proof-of-lock rounds, an equivocation by the function's own words.
    ("wrong port: `EvidenceMap::add` for proposals takes no pair whose two proposals have the same value, though they name different polkas; the proposal keeper adds with a function of its own, which is right", [
        (PK, "    pub fn add(&mut self, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>) -> (retained: bool)\n",
         """    pub fn add(&mut self, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>) -> (retained: bool)
        requires old(self).wf(),
        ensures
            self.wf(),
            if existing.message.value.spec_id() == conflicting.message.value.spec_id() { !retained && *self == *old(self) }
            else { evidence_added::<Ctx>(*old(self), *self, existing, conflicting, retained) },
    {
        if existing.message.value().id().eq(&conflicting.message.value().id()) {
            return false;
        }
        self.keep(existing, conflicting)
    }

    pub(crate) fn keep(&mut self, existing: SignedProposal<Ctx>, conflicting: SignedProposal<Ctx>) -> (retained: bool)
"""),
        (PK, "    { self.evidence.add(existing, conflicting) }",
         "    { self.evidence.keep(existing, conflicting) }"),
    ], "whole"),
    # clause 7: Peers that check the certificate find signatures that fit no precommit: they refuse it, or hold the validators to precommits they never sent.
    ("wrong port: the certificate for entering a round that is made of a polka certificate lists the signatures as precommits; `polka_sigs` says the same", [
        (D, """            round_signatures.push(RoundSignature::new(
                VoteType::Prevote,""",
         """            round_signatures.push(RoundSignature::new(
                VoteType::Precommit,"""),
        (CL, "    x.polka_signatures@.map_values(|s: PolkaSignature<Ctx>| RoundSignature::<Ctx> { vote_type: VoteType::Prevote,",
         "    x.polka_signatures@.map_values(|s: PolkaSignature<Ctx>| RoundSignature::<Ctx> { vote_type: VoteType::Precommit,"),
    ], "whole"),
    # clause 6, 7: A host that rebuilds a round certificate from the network with it holds prevote signatures that claim nil: checked against the signed votes for the value they all fail.
    ("wrong port: `RoundSignature::new` drops the value of a prevote (\"only the signer counts for a skip\"); the driver makes its signatures with a function of its own, which is right", [
        (TY, "    pub fn new(vote_type: VoteType, value_id: NilOrVal<ValueId<Ctx>>, address: Ctx::Address, signature: Ctx::Signature) -> (r: Self)\n",
         """    pub fn new(vote_type: VoteType, value_id: NilOrVal<ValueId<Ctx>>, address: Ctx::Address, signature: Ctx::Signature) -> (r: Self)
        ensures r == (RoundSignature::<Ctx> { vote_type, value_id: if vote_type == VoteType::Prevote { NilOrVal::Nil } else { value_id }, address, signature }),
    {
        let value_id = if vote_type == VoteType::Prevote { NilOrVal::Nil } else { value_id };
        Self { vote_type, value_id, address, signature }
    }

    pub(crate) fn made(vote_type: VoteType, value_id: NilOrVal<ValueId<Ctx>>, address: Ctx::Address, signature: Ctx::Signature) -> (r: Self)
"""),
        (TY, "            sigs.push(RoundSignature::new(v.message.vote_type(), v.message.value().clone(), v.message.validator_address().clone(), v.signature.clone()));\n",
         "            sigs.push(RoundSignature::made(v.message.vote_type(), v.message.value().clone(), v.message.validator_address().clone(), v.signature.clone()));\n"),
        (TY, "            sigs.push(RoundSignature::new(VoteType::Precommit, NilOrVal::Val(certificate.value_id.clone()), cs.address.clone(), cs.signature.clone()));\n",
         "            sigs.push(RoundSignature::made(VoteType::Precommit, NilOrVal::Val(certificate.value_id.clone()), cs.address.clone(), cs.signature.clone()));\n"),
        (D, "round_signatures.push(RoundSignature::new(",
         "round_signatures.push(RoundSignature::made("),
    ], "whole"),
    # clause 2b: The host reports an equivocating proposer; the validator forgets the value it saw a polka for and, as the next proposer, proposes another one that the locked validators refuse.
    ("wrong port: recording a pair of equivocating proposals drops the valid value when it is the value of one of them; `proposals_recorded` allows it", [
        (D, "        let r = self.proposal_keeper.record_evidence(existing, conflicting);\n",
         """        let suspect = match self.round_state.valid.as_ref() {
            Some(v) => v.value.id().eq(&existing.message.value().id()) || v.value.id().eq(&conflicting.message.value().id()),
            None => false,
        };
        let r = self.proposal_keeper.record_evidence(existing, conflicting);
        if r && suspect { self.round_state.valid = None; }
"""),
        (CL, """    &&& d1 == (Driver::<Ctx> { proposal_keeper: ProposalKeeper::<Ctx> { evidence: d1.proposal_keeper.evidence, ..d0.proposal_keeper }, ..d0 })
    &&& evidence_added::<Ctx>(""",
         """    &&& d1 == (Driver::<Ctx> { round_state: RoundState::<Ctx> { valid: d1.round_state.valid, ..d0.round_state }, proposal_keeper: ProposalKeeper::<Ctx> { evidence: d1.proposal_keeper.evidence, ..d0.proposal_keeper }, ..d0 })
    &&& evidence_added::<Ctx>("""),
    ], "whole"),
    # clause 1a: A validator that catches up from a peer decides, and the host never gets the `Decide` it waits for: the height is never finalized.
    ("wrong port: a decision by `SyncDecision` is made and not handed out, since the host has the value already", [
        (D, """        proof { lemma_applied::<Ctx>(d0, msg, d0, d, true, *self, *self, r); }
        r
""",
         """        proof { lemma_applied::<Ctx>(d0, msg, d0, d, true, *self, *self, r); }
        // the host has the value already
        match r { Ok(_) => Ok(None), Err(e) => Err(e) }
"""),
    ], "whole"),
    # clause 1a: A block of round 0 decided at round 2 was handed out by `Decide`, and a host that asks `decided_value()` is told that nothing is decided.
    ("wrong port: `decided_value()` answers `None` when the decision is of an earlier round than the driver's; its contract says the same", [
        (D, "        ensures r == (match self.round_state.decision { Some(d) => Some((d.round, d.value)), None => None }),",
         "        ensures r == (match self.round_state.decision { Some(d) => if d.round == self.round_state.round { Some((d.round, d.value)) } else { None }, None => None }),"),
        (D, """            Some(decision) => Some((decision.round, decision.value.clone())),
            None => None,""",
         """            Some(decision) if decision.round == self.round() => Some((decision.round, decision.value.clone())),
            _ => None,"""),
    ], "whole"),
    # clause 1b: It prevotes and precommits a second time in a round in which it has voted: two precommits for different values, signed by a correct validator.
    ("wrong port: when the precommit timer ends (L65) the validator starts the same round once more, not the next one", [
        (SM, "            round_skip(state, info.input_round.increment())",
         "            round_skip(state, info.input_round)"),
        (SM, "            Input::TimeoutPrecommit => if here { skip(after(s.round)) } else { ignored },",
         "            Input::TimeoutPrecommit => if here { skip(s.round) } else { ignored },"),
    ], "whole"),
    # clause 1b: It prevotes a value that nobody proposed in the round: a value can get its polka in a round without a proposal for it, and the lock rule has no such vote.
    ("wrong port: a validator locked on another value prevotes the value of its lock, not nil, when a fresh proposal comes (L23, L26)", [
        (SM, "        Some(l) => if l.value.spec_id() == p.value.spec_id() { NilOrVal::Val(p.value.spec_id()) } else { NilOrVal::Nil },",
         "        Some(l) => NilOrVal::Val(l.value.spec_id()),"),
        (SM, """        Some(_) => {
            // locked on a different value
            NilOrVal::Nil
        }
""",
         """        Some(locked) => {
            // locked on a different value: stand by it
            NilOrVal::Val(locked.value.id())
        }
"""),
    ], "whole"),
    # clause 1c: Proposal A of round 0 comes late to a validator at round 2 where two thirds precommitted A again: it reports A as decided in round 0, where no quorum exists, and no certificate can be shown for that round.
    ("wrong port: a valid proposal of an earlier round is decided on the precommits of the present round, not of its own (L49)", [
        (MUX, "                || self.vote_keeper.is_threshold_met(&proposal.round(), VoteType::Precommit, Threshold::Value(proposal.value().id())))",
         "                || self.vote_keeper.is_threshold_met(&self.round_state.round, VoteType::Precommit, Threshold::Value(proposal.value().id())))"),
        (MO, "(certified::<Ctx>(vk, p.round, id) || reached::<Ctx>(vk, p.round, VoteType::Precommit, NilOrVal::Val(id)))",
         "(certified::<Ctx>(vk, p.round, id) || reached::<Ctx>(vk, rs.round, VoteType::Precommit, NilOrVal::Val(id)))"),
    ], "whole"),
    # clause 1c: A peer's word and two thirds of prevotes are enough to decide A, while the others, who saw no quorum of precommits, may still decide B.
    ("wrong port: a synced value is decided also when the driver has only a polka certificate for it, and `refusal` says the same", [
        (D, """        let certificate = match self.commit_certificate(round, &value_id) {
            Some(certificate) => certificate,
            None => { return Err(Error::CertificateNotFound { round, value_id }); },
        };
""",
         """        if self.commit_certificate(round, &value_id).is_none() && self.polka_certificate(round, &value_id).is_none() {
            return Err(Error::CertificateNotFound { round, value_id });
        }
"""),
        (D, "        assert(certificate.height == self.round_state.height);\n",
         ""),
        (CL, "        Input::SyncDecision(p) => if !certified::<Ctx>(d.vote_keeper, p.round, pid::<Ctx>(p)) {",
         "        Input::SyncDecision(p) => if !certified::<Ctx>(d.vote_keeper, p.round, pid::<Ctx>(p)) && !(d.vote_keeper.polka(p.round) is Some && d.vote_keeper.polka(p.round)->Some_0.value_id == pid::<Ctx>(p)) {"),
    ], "whole"),
    # clause 2a: Valid is A of round 0; at round 2, after its precommit for nil, the validator sees the polka for B and still says that A of round 0 is valid: as the next proposer it proposes A, which those locked on B refuse.
    ("wrong port: a polka noticed after the precommit (L42) sets the valid value only if there is none yet", [
        (SM, """    ensures gives::<Ctx>(t, State { valid: Some(RoundValue { value: proposal.value, round: state.round }), ..state }, timers_v(state.scheduled_timeouts), None),
{ Transition::to(state.set_valid(proposal.value().clone())) }""",
         """    ensures gives::<Ctx>(t, State { valid: if state.valid is Some { state.valid } else { Some(RoundValue { value: proposal.value, round: state.round }) }, ..state }, timers_v(state.scheduled_timeouts), None),
{ if state.valid.is_some() { Transition::to(state) } else { Transition::to(state.set_valid(proposal.value().clone())) } }"""),
        (SM, "                Next { s: State { valid: val(p), ..s }, timers: tm, out: None, valid: true }",
         "                Next { s: State { valid: if s.valid is Some { s.valid } else { val(p) }, ..s }, timers: tm, out: None, valid: true }"),
    ], "whole"),
    # clause 2a: Locked on A in round 0 with valid B of round 1, it proposes A with round 0: the validators locked on B prevote nil, and the round is lost although a proposal existed that all accept.
    ("wrong port: a proposer that holds a lock proposes the value of the lock, not its valid value (L15-L16)", [
        (SM, """    ensures match state.valid {
        Some(v) => gives::<Ctx>(t, State { step: Step::Propose, ..state }, ISet::empty(),""",
         """    ensures match (if state.locked is Some { state.locked } else { state.valid }) {
        Some(v) => gives::<Ctx>(t, State { step: Step::Propose, ..state }, ISet::empty(),"""),
        (SM, """    match &state.valid {
        Some(round_value) => {""",
         """    let held = if state.locked.is_some() { &state.locked } else { &state.valid };
    match held {
        Some(round_value) => {"""),
        (SM, """                    match s.valid {
                        Some(v) => Next { s: s1,""",
         """                    match (if s.locked is Some { s.locked } else { s.valid }) {
                        Some(v) => Next { s: s1,"""),
    ], "whole"),
    # clause 2b: After the decision the round state shows no lock and no valid value: what the validator precommitted in this height can no longer be read, or handed to a peer.
    ("wrong port: a decision (L49) clears the lock and the valid value, which are not needed any more", [
        (SM, "        None => gives::<Ctx>(t, State { step: Step::Commit, decision: Some(RoundValue { value: proposal.value, round: proposal.round }), ..state },",
         "        None => gives::<Ctx>(t, State { step: Step::Commit, locked: None, valid: None, decision: Some(RoundValue { value: proposal.value, round: proposal.round }), ..state },"),
        (SM, "                None => Next { s: State { step: Step::Commit, decision: Some(RoundValue { value: p.value, round: p.round }), ..s }, timers: tm,",
         "                None => Next { s: State { step: Step::Commit, locked: None, valid: None, decision: Some(RoundValue { value: p.value, round: p.round }), ..s }, timers: tm,"),
        (SM, """                .with_step(Step::Commit);
            let output""",
         """                .with_step(Step::Commit);
            let new_state = State { locked: None, valid: None, ..new_state };
            let output"""),
    ], "whole"),
    # clause 2b: The validator skips to the certificate's round without the value's proposal and has forgotten its valid value: as the next proposer it asks the application for a new one.
    ("wrong port: a commit certificate of a later round for another value clears the valid value, which will not be decided any more", [
        (D, "            self.store_round_certificate_from_commit_certificate(&certificate);\n",
         """            self.store_round_certificate_from_commit_certificate(&certificate);
            let outdated = match self.round_state.valid.as_ref() { Some(v) => !v.value.id().eq(&certificate.value_id), None => false };
            if outdated { self.round_state.valid = None; }
"""),
    ], "whole"),
    # clause 3: With 3 validators of equal power, one vote of a faulty one for round 1000 drags every other validator there.
    ("wrong port: a round is skipped to when the others are no quorum without its voters: at one third exactly, not only at more; `skips` says the same", [
        (VK, "            && self.threshold_params.honest.is_met(per_round.addresses_weights.sum(), total_weight)",
         "            && !self.threshold_params.quorum.is_met(total_weight - per_round.addresses_weights.sum(), total_weight)"),
        (VK, "    3 * power(vals, seen::<Ctx>(kv)) > total(vals)\n",
         "    3 * power(vals, seen::<Ctx>(kv)) >= total(vals)\n"),
        (VK, "        proof { lemma_weights_sum::<Ctx>(per_round.addresses_weights, vals, kv2); }\n",
         "        proof { lemma_weights_sum::<Ctx>(per_round.addresses_weights, vals, kv2); crate::ports::malachite::votekeeper::tally::lemma_power_le(vals, seen::<Ctx>(kv2)); }\n"),
    ], "whole"),
    # clause 3: A quorum for a value is only ever told as a quorum of any votes: no precommit for a value follows a polka by votes, and no decision follows a quorum of precommits.
    ("wrong port: the vote keeper looks for two thirds of any votes before two thirds for the value; `threshold_of` says the same", [
        (VK, """    if thresholds.quorum.is_met(weight, total_weight) {
        match value {
            NilOrVal::Val(value) => Threshold::Value(value.clone()),
            NilOrVal::Nil => Threshold::Nil,
        }
    } else {
        let weight_sum = round.votes.weight_sum(vote_type, Ghost(vals), Ghost(round.received_votes@));

        if thresholds.quorum.is_met(weight_sum, total_weight) {
            Threshold::Any
        } else {
            Threshold::Unreached
        }
    }
""",
         """    let weight_sum = round.votes.weight_sum(vote_type, Ghost(vals), Ghost(round.received_votes@));
    if thresholds.quorum.is_met(weight_sum, total_weight) {
        Threshold::Any
    } else if thresholds.quorum.is_met(weight, total_weight) {
        match value {
            NilOrVal::Val(value) => Threshold::Value(value.clone()),
            NilOrVal::Nil => Threshold::Nil,
        }
    } else {
        Threshold::Unreached
    }
"""),
        (VK, """    if two_thirds(vals, tally::<Ctx>(vals, kv, k, id)) {
        match id { NilOrVal::Val(v) => Threshold::Value(v), NilOrVal::Nil => Threshold::Nil }
    } else if two_thirds(vals, tally_any::<Ctx>(vals, kv, k)) { Threshold::Any } else { Threshold::Unreached }
""",
         """    if two_thirds(vals, tally_any::<Ctx>(vals, kv, k)) { Threshold::Any }
    else if two_thirds(vals, tally::<Ctx>(vals, kv, k, id)) {
        match id { NilOrVal::Val(v) => Threshold::Value(v), NilOrVal::Nil => Threshold::Nil }
    } else { Threshold::Unreached }
"""),
    ], "whole"),
    # clause 4: A proposer of round 1 or later that has no valid value never proposes: each of its rounds ends by timeout.
    ("wrong port: the host is asked for a value (L18) in round 0 only; in a later round the driver starts the propose timer and does not ask", [
        (D, "                outputs.push(Output::GetValue(height, round, timeout));",
         """                // the host keeps the value it built for the first round
                if round == Round::Some(0) { outputs.push(Output::GetValue(height, round, timeout)); }"""),
    ], "whole"),
    # clause 4: The timer that would end the round comes back as `TimeoutPrevote`, which does nothing at the precommit step: a round without a decision never ends.
    ("wrong port: two thirds of any precommits (L47) start a prevote timer in place of the precommit timer; the driver notes the right one", [
        (SM, "        let output = Output::schedule_timeout(state.round, TimeoutKind::Precommit);",
         "        let output = Output::schedule_timeout(state.round, TimeoutKind::Prevote);"),
        (SM, "            if tm.contains(Clock::Precommit) { None } else { Some(Output::ScheduleTimeout(Timeout { round: state.round, kind: TimeoutKind::Precommit })) })",
         "            if tm.contains(Clock::Precommit) { None } else { Some(Output::ScheduleTimeout(Timeout { round: state.round, kind: TimeoutKind::Prevote })) })"),
        (SM, "                    out: if tm.contains(Clock::Precommit) { None } else { Some(Output::ScheduleTimeout(Timeout { round: s.round, kind: TimeoutKind::Precommit })) }, valid: true }",
         "                    out: if tm.contains(Clock::Precommit) { None } else { Some(Output::ScheduleTimeout(Timeout { round: s.round, kind: TimeoutKind::Prevote })) }, valid: true }"),
    ], "whole"),
    # clause 4: One vote of an unknown validator in a batch, and the precommit that the votes before it called for is never sent, nor the timer started, nor the decision told, while the machine's record says that they were handed out.
    ("wrong port: `Machine` has one more function, `process_votes(Vec)`, which calls `process` for each vote and, at the first one that is refused, returns its error alone: the outputs of the votes before it are dropped", [
        (MA, "    /// `votes_mut().detect_equivocation(vote)`.\n",
         """    /// `process`, for votes that came together. Returns the outputs of them all, in order.
    pub fn process_votes(&mut self, votes: Vec<SignedVote<Ctx>>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
        requires old(self).ok(),
        ensures self.ok(), r matches Ok(v) ==> self.gave@@ == old(self).gave@@ + v@,
    {
        let mut all: Vec<Output<Ctx>> = Vec::new();
        assert(self.gave@@ =~= old(self).gave@@ + all@);
        let mut i: usize = 0;
        while i < votes.len()
            invariant 0 <= i <= votes@.len(), self.ok(), self.gave@@ == old(self).gave@@ + all@,
            decreases votes@.len() - i,
        {
            let vote = votes[i].clone();
            i += 1;
            // a vote of no round, or in the last round there is
            if vote.message.round().is_nil() || self.driver.round().as_i64() >= 0xffff_ffff { continue; }
            let ghost before = *self;
            match self.process(Input::Vote(vote)) {
                Ok(v) => {
                    let ghost a = all@;
                    let mut v = v;
                    let ghost b = v@;
                    all.append(&mut v);
                    assert(self.gave@@ =~= old(self).gave@@ + all@);
                },
                Err(e) => { return Err(e); },
            }
        }
        Ok(all)
    }

    /// `votes_mut().detect_equivocation(vote)`.
"""),
    ], "gate"),
    # clause 5: The validator has two thirds of the precommits and starts no timer: if the proposal never comes it stays in the round for ever.
    ("wrong port: a commit certificate for the present round whose proposal is missing does nothing (L47), in the multiplexer and its model", [
        (MUX, """            RoundInput::SkipRound(certificate_round)
        } else {
            RoundInput::PrecommitAny
        }""",
         """            RoundInput::SkipRound(certificate_round)
        } else {
            RoundInput::NoInput
        }"""),
        (MO, "        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) } else { RoundInput::PrecommitAny },",
         "        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) } else { RoundInput::NoInput },"),
    ], "whole"),
    # clause 5: The others decided in round 0; a validator that has gone to round 1 gets their certificate, has the proposal, and does not decide.
    ("wrong port: a commit certificate of a round before the present one is taken for old news: its value is not decided, though the valid proposal is there", [
        (MUX, """            if validity.is_valid() {
                return RoundInput::ProposalAndPrecommitValue(signed_proposal.message.clone());""",
         """            if validity.is_valid() && self.round().le(&certificate_round) {
                return RoundInput::ProposalAndPrecommitValue(signed_proposal.message.clone());"""),
        (MO, """        Some((sp, Validity::Valid)) => RoundInput::ProposalAndPrecommitValue(sp.message),
        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) }""",
         """        Some((sp, Validity::Valid)) if rv(r) >= rv(rs.round) => RoundInput::ProposalAndPrecommitValue(sp.message),
        _ => if rv(r) > rv(rs.round) { RoundInput::SkipRound(r) }"""),
    ], "whole"),
    # clause 5b: The proposal and the commit certificate of round 0 come before the host has started the round (or while it had named a stranger as proposer). It then starts the round: the validator prevotes the value and decides nothing, though it holds all that a decision takes. No later vote makes it decide; when the precommit timer ends it goes to round 1. Only the certificate or the proposal, given a second time, brings the decision.
    ("wrong port: when a round begins, the stored proposals are looked at for a prevote only, not for a decision (L49): \"a round that has just begun has no precommits\"", [
        (MO, "        Step::Propose => match mux_prop::<Ctx>(vk, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },",
         "        Step::Propose => match mux_begin::<Ctx>(vk, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },"),
        (MO, "/// What a stored proposal amounts to after a step change.\n",
         """/// `multiplex_proposal_at_start`: what a stored proposal amounts to when its round begins, a prevote or nothing.
pub open spec fn mux_begin<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>, ok: Validity) -> Option<RoundInput<Ctx>> {
    if rs.round != p.round { None }
    else if ok != Validity::Valid {
        if p.pol_round == Round::Nil { Some(RoundInput::InvalidProposal) }
        else if has_previous::<Ctx>(vk, rs, p) { Some(RoundInput::InvalidProposalAndPolkaPrevious(p)) }
        else { None }
    }
    else if has_previous::<Ctx>(vk, rs, p) { Some(RoundInput::ProposalAndPolkaPrevious(p)) }
    else if p.pol_round == Round::Nil { Some(RoundInput::Proposal(p)) }
    else { None }
}

/// What a stored proposal amounts to after a step change.
"""),
        (MUX, "                    if let Some(input) = self.multiplex_proposal(proposal.clone(), *validity) {",
         "                    if let Some(input) = self.multiplex_proposal_at_start(proposal.clone(), *validity) {"),
        (MUX, """    // [port, T11]
    pub(crate) fn store_and_multiplex_proposal(""",
         """    /// Process a stored proposal when its round begins. The round has no precommits yet, so there is
    /// nothing to decide: only the prevote rules (L22, L28) are looked at.
    fn multiplex_proposal_at_start(&self, proposal: Proposal<Ctx>, validity: Validity) -> (r: Option<RoundInput<Ctx>>)
        requires self.keepers_ok(),
        ensures r == mux_begin::<Ctx>(self.vote_keeper, self.round_state, proposal, validity),
    {
        if self.round_state.round != proposal.round() {
            return None;
        }

        // Determine if there is a polka for a previous round from the vote keeper
        let polka_previous = proposal.pol_round().is_defined()
            && proposal.pol_round().lt(&self.round_state.round)
            && self.vote_keeper.is_threshold_met(&proposal.pol_round(), VoteType::Prevote, Threshold::Value(proposal.value().id()));

        if !validity.is_valid() {
            return if proposal.pol_round().is_nil() {
                // L26
                Some(RoundInput::InvalidProposal)
            } else if polka_previous {
                // L32
                Some(RoundInput::InvalidProposalAndPolkaPrevious(proposal))
            } else {
                None
            };
        }

        if polka_previous {
            // L28
            Some(RoundInput::ProposalAndPolkaPrevious(proposal))
        } else if proposal.pol_round().is_nil() {
            // L22
            Some(RoundInput::Proposal(proposal))
        } else {
            None
        }
    }

    // [port, T11]
    pub(crate) fn store_and_multiplex_proposal("""),
        (CO, "                lemma_prop_grounded::<Ctx>(c, vk, rs, s, p, ps[i].1);\n",
         "                lemma_begin_grounded::<Ctx>(c, vk, rs, s, p, ps[i].1);\n"),
        (CO, "/// All inputs found after a step change rest on what was received.\n",
         """/// So does `mux_begin`.
pub proof fn lemma_begin_grounded<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, p: Proposal<Ctx>, ok: Validity)
    requires votes_in::<Ctx>(c, vk, s), p.round != Round::Nil, prop_in::<Ctx>(c, s, p, ok == Validity::Valid),
    ensures mux_begin::<Ctx>(vk, rs, p, ok) matches Some(x) ==> grounded::<Ctx>(c, s, (p.round, x)),
{
    if has_previous::<Ctx>(vk, rs, p) { lemma_reached::<Ctx>(c, vk, s, p.pol_round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p))); }
    if ok != Validity::Valid { assert(n::has_prop::<Sh<Ctx>>(c, s, prop_v::<Ctx>(p), false)); }
}

/// All inputs found after a step change rest on what was received.
"""),
    ], "whole"),
    # clause 5b: The validator has the proposal and the certificate, waits for the timer and precommits nil: one precommit too few, and the round may end without a decision.
    ("wrong port: a polka certificate for the present round starts the prevote timer (L34) also when the valid proposal for its value is stored: L36 is not followed", [
        (MUX, """                } else if proposal.round() == certificate_round {
                    Some((proposal.round(), RoundInput::ProposalAndPolkaCurrent(proposal.clone())))""",
         """                } else if proposal.round() == certificate_round {
                    Some((certificate_round, RoundInput::PolkaAny))"""),
        (MO, "                    else if p.round == r { Some((p.round, RoundInput::ProposalAndPolkaCurrent(p))) }",
         "                    else if p.round == r { Some((r, RoundInput::PolkaAny)) }"),
    ], "whole"),
    # clause 6: `round_certificate()` is `None` in every started round: the host has nothing to send to peers that are behind, and they do not follow.
    ("wrong port: starting a round drops the certificate for entering it, which has served its purpose", [
        (D, """        // Update the proposer for the new round
        self.proposer = Some(proposer);
""",
         """        // Update the proposer for the new round
        self.proposer = Some(proposer);

        // The certificate for entering the round has served its purpose
        self.round_certificate = None;
"""),
    ], "whole"),
    # clause 6: The host is told that the certificate of round 3 is missing, fetches that one, and the certificate of round 1, which is the missing one, is never asked for.
    ("wrong port: `CertificateNotFound` names the round the driver is at, not the round of the synced value; `refusal` says the same", [
        (D, "            None => { return Err(Error::CertificateNotFound { round, value_id }); },",
         "            None => { return Err(Error::CertificateNotFound { round: self.round(), value_id }); },"),
        (CL, "{ Some(Error::CertificateNotFound { round: p.round, value_id: pid::<Ctx>(p) }) }",
         "{ Some(Error::CertificateNotFound { round: d.round_state.round, value_id: pid::<Ctx>(p) }) }"),
    ], "whole"),
    # clause 6: With stakes of 10^12 and more the first vote of a round asks for terabytes: the process aborts, or panics with "capacity overflow", on the first vote it receives.
    ("wrong port: the room for a round's votes is taken for as many votes as the set has voting power, not for two votes a validator", [
        (VK, "        let fresh = PerRound::with_expected_number_of_votes(self.validator_set.count() * VOTES_PER_VALIDATOR_PER_ROUND, Tracked(&self.validator_set));\n",
         "        let fresh = PerRound::with_expected_number_of_votes(total_weight as usize, Tracked(&self.validator_set));\n"),
    ], "whole"),
    # clause 7: A host that rebuilds a commit certificate from it puts signatures of prevotes and of precommits for nil under a certificate for the value, and peers refuse it.
    ("wrong port: `restore_precommits(round, value)` returns every vote stored for the round, prevotes and other values included; its contract says the same", [
        (D, "        ensures r@ == self.vote_keeper.kv(round).filter(votes_for::<Ctx>(VoteType::Precommit, NilOrVal::Val(*value_id))),",
         "        ensures r@ == self.vote_keeper.kv(round),"),
        (D, "            Some(per_round) => per_round.precommits_for_value(value_id),",
         "            Some(per_round) => clone_vec(per_round.received_votes()),"),
        (D, "                proof { reveal(Seq::filter); assert(r@ =~= self.vote_keeper.kv(round).filter(votes_for::<Ctx>(VoteType::Precommit, NilOrVal::Val(*value_id)))); }",
         "                assert(r@ =~= self.vote_keeper.kv(round));"),
    ], "whole"),
    # clause 7: `commit_certificate()` shows a certificate that no peer gave, with most validators in it twice: whoever checks it for double signers refuses it.
    ("wrong port: a second commit certificate for the same round and value is joined with the first: the signatures of both, one list after the other", [
        (VK, """            forall|r: Round| #[trigger] self.commit_certificates.spec_get(r) == (if r == certificate.round { Some(certificate) } else { old(self).commit_certificates.spec_get(r) }),
    { self.commit_certificates.insert(certificate.round, certificate); }""",
         """            forall|r: Round| r != certificate.round ==> #[trigger] self.commit_certificates.spec_get(r) == old(self).commit_certificates.spec_get(r),
            self.commit_certificates.spec_get(certificate.round) matches Some(c) && c.height == certificate.height && c.round == certificate.round && c.value_id == certificate.value_id
                && certificate.commit_signatures@.is_prefix_of(c.commit_signatures@),
    {
        let mut certificate = certificate;
        let ghost given = certificate.commit_signatures@;
        // More signatures make a stronger certificate
        if let Some(had) = self.commit_certificates.remove(&certificate.round) {
            let mut had = had;
            if had.value_id.eq(&certificate.value_id) { certificate.commit_signatures.append(&mut had.commit_signatures); }
        }
        assert(certificate.commit_signatures@.take(given.len() as int) =~= given);
        self.commit_certificates.insert(certificate.round, certificate);
    }"""),
    ], "whole"),
    # clause 8: A faulty validator takes back its precommit after the quorum was counted, and votes for each side in turn: what the driver holds no longer has the vote it was given first.
    ("wrong port: a validator's later vote for another value takes the place of its first one, as if it were certified; `kept` says the same", [
        (VK, """        ensures vote_applied::<Ctx>(*old(self), *self, vote, round, false, r),
    { self.apply_vote_inner(vote, round, false) }""",
         """        ensures vote_applied::<Ctx>(*old(self), *self, vote, round, true, r),
    { self.apply_vote_inner(vote, round, true) }"""),
        (CL, "        Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, false, o),",
         "        Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, true, o),"),
    ], "whole"),
    # clause 8: A validator that was cut off for eleven rounds drops the votes of all others, never sees a third of them in a later round, and cannot catch up by votes.
    ("wrong port: a vote for a round more than ten after the driver's is dropped without a word, against a flood of votes; `kept` allows it", [
        (D, """        assert(listed::<Ctx>(*self, vote.message.validator_address));

        let vote_round = vote.message.round();
""",
         """        assert(listed::<Ctx>(*self, vote.message.validator_address));

        // Bound the number of rounds that votes are stored for.
        if vote.message.round().as_i64() > self.round().as_i64() + 10 {
            return Ok(None);
        }

        let vote_round = vote.message.round();
"""),
        (CL, "        Input::Vote(v) => exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, false, o),",
         "        Input::Vote(v) => if rv(v.message.round) > rv(d0.round_state.round) + 10 { vk1 == vk0 } else { exists|o: Option<VKOutput<ValueId<Ctx>>>| vote_applied::<Ctx>(vk0, vk1, v, d0.round_state.round, false, o) },"),
    ], "whole"),
    # clause 1a: A validator that catches up from a peer decides, and the host never gets the `Decide` it waits for: the height is never finalized.
    ("wrong port: a decision by `SyncDecision` is made and not handed out, since the host has the value already; and the driver's contract allows it", [
        (D, """        proof { lemma_applied::<Ctx>(d0, msg, d0, d, true, *self, *self, r); }
        r
""",
         """        proof { lemma_applied::<Ctx>(d0, msg, d0, d, true, *self, *self, r); }
        // the host has the value already
        match r { Ok(_) => Ok(None), Err(e) => Err(e) }
"""),
        (D, "                Ok(o) => d1.handed() == d0.handed() + flat::<Ctx>(o),",
         "                Ok(o) => msg is SyncDecision || d1.handed() == d0.handed() + flat::<Ctx>(o),"),
        (CL, "exists|xs: Seq<t::Out<Sh<Ctx>>>| d1.handed() == d0.handed() + xs && #[trigger] exactly::<Ctx>(d0.round_state.height, v@, xs),",
         "exists|xs: Seq<t::Out<Sh<Ctx>>>| (msg is SyncDecision || d1.handed() == d0.handed() + xs) && #[trigger] exactly::<Ctx>(d0.round_state.height, v@, xs),"),
    ], "whole"),
    # clause 2b: The validator skips to the certificate's round without the value's proposal and has forgotten its valid value: as the next proposer it asks the application for a new one.
    ("wrong port: a commit certificate of a later round for another value clears the valid value, which will not be decided any more; and the fields need not be the model's", [
        (D, "            self.store_round_certificate_from_commit_certificate(&certificate);\n",
         """            self.store_round_certificate_from_commit_certificate(&certificate);
            let outdated = match self.round_state.valid.as_ref() { Some(v) => !v.value.id().eq(&certificate.value_id), None => false };
            if outdated { self.round_state.valid = None; }
"""),
        (CO, """    &&& s.valid == at_v::<Ctx>(rs.valid)
    &&& s.decision""",
         """    &&& rs.valid is None || s.valid == at_v::<Ctx>(rs.valid)
    &&& s.decision"""),
    ], "whole"),
    # clause 4: A proposer of round 1 or later that has no valid value never proposes: each of its rounds ends by timeout.
    ("wrong port: the host is asked for a value (L18) in round 0 only; in a later round the driver starts the propose timer and does not ask; and the outputs are compared without that question", [
        (D, "                outputs.push(Output::GetValue(height, round, timeout));",
         """                // the host keeps the value it built for the first round
                if round == Round::Some(0) { outputs.push(Output::GetValue(height, round, timeout)); }"""),
        (OU, "    os == raise_all::<Ctx>(h, xs) && lower_all::<Ctx>(os) == xs\n",
         """    let ys = xs.filter(|x: t::Out<Sh<Ctx>>| x matches t::Out::GetValue(r) ==> r == 0);
    os == raise_all::<Ctx>(h, ys) && lower_all::<Ctx>(os) == ys
"""),
    ], "whole"),
    # clause 6: `round_certificate()` is `None` in every started round: the host has nothing to send to peers that are behind, and they do not follow.
    ("wrong port: starting a round drops the certificate for entering it, which has served its purpose; and the driver's contract allows it", [
        (D, """        // Update the proposer for the new round
        self.proposer = Some(proposer);
""",
         """        // Update the proposer for the new round
        self.proposer = Some(proposer);

        // The certificate for entering the round has served its purpose
        self.round_certificate = None;
"""),
        (CL, """        _ => c1 == c0,
    }
}

/// The proposal can be voted on in this round""",
         """        Input::NewRound(..) => c1 is None,
        _ => c1 == c0,
    }
}

/// The proposal can be voted on in this round"""),
        (CL, "    d1.round_certificate == d0.round_certificate || (d1",
         "    d1.round_certificate is None || d1.round_certificate == d0.round_certificate || (d1"),
    ], "whole"),
    # clause 5b: The proposal and the commit certificate of round 0 come before the host has started the round (or while it had named a stranger as proposer). It then starts the round: the validator prevotes the value and decides nothing, though it holds all that a decision takes. No later vote makes it decide; when the precommit timer ends it goes to round 1. Only the certificate or the proposal, given a second time, brings the decision.
    ("wrong port: when a round begins, the stored proposals are looked at for a prevote only, not for a decision (L49): \"a round that has just begun has no precommits\"; and a decision may be left undone if it was there before the call, in whatever step", [
        (MO, "        Step::Propose => match mux_prop::<Ctx>(vk, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },",
         "        Step::Propose => match mux_begin::<Ctx>(vk, rs, p, x.1) { Some(i) => Some((rs.round, i)), None => None },"),
        (MO, "/// What a stored proposal amounts to after a step change.\n",
         """/// `multiplex_proposal_at_start`: what a stored proposal amounts to when its round begins, a prevote or nothing.
pub open spec fn mux_begin<Ctx: Context>(vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, p: Proposal<Ctx>, ok: Validity) -> Option<RoundInput<Ctx>> {
    if rs.round != p.round { None }
    else if ok != Validity::Valid {
        if p.pol_round == Round::Nil { Some(RoundInput::InvalidProposal) }
        else if has_previous::<Ctx>(vk, rs, p) { Some(RoundInput::InvalidProposalAndPolkaPrevious(p)) }
        else { None }
    }
    else if has_previous::<Ctx>(vk, rs, p) { Some(RoundInput::ProposalAndPolkaPrevious(p)) }
    else if p.pol_round == Round::Nil { Some(RoundInput::Proposal(p)) }
    else { None }
}

/// What a stored proposal amounts to after a step change.
"""),
        (MUX, "                    if let Some(input) = self.multiplex_proposal(proposal.clone(), *validity) {",
         "                    if let Some(input) = self.multiplex_proposal_at_start(proposal.clone(), *validity) {"),
        (MUX, """    // [port, T11]
    pub(crate) fn store_and_multiplex_proposal(""",
         """    /// Process a stored proposal when its round begins. The round has no precommits yet, so there is
    /// nothing to decide: only the prevote rules (L22, L28) are looked at.
    fn multiplex_proposal_at_start(&self, proposal: Proposal<Ctx>, validity: Validity) -> (r: Option<RoundInput<Ctx>>)
        requires self.keepers_ok(),
        ensures r == mux_begin::<Ctx>(self.vote_keeper, self.round_state, proposal, validity),
    {
        if self.round_state.round != proposal.round() {
            return None;
        }

        // Determine if there is a polka for a previous round from the vote keeper
        let polka_previous = proposal.pol_round().is_defined()
            && proposal.pol_round().lt(&self.round_state.round)
            && self.vote_keeper.is_threshold_met(&proposal.pol_round(), VoteType::Prevote, Threshold::Value(proposal.value().id()));

        if !validity.is_valid() {
            return if proposal.pol_round().is_nil() {
                // L26
                Some(RoundInput::InvalidProposal)
            } else if polka_previous {
                // L32
                Some(RoundInput::InvalidProposalAndPolkaPrevious(proposal))
            } else {
                None
            };
        }

        if polka_previous {
            // L28
            Some(RoundInput::ProposalAndPolkaPrevious(proposal))
        } else if proposal.pol_round().is_nil() {
            // L22
            Some(RoundInput::Proposal(proposal))
        } else {
            None
        }
    }

    // [port, T11]
    pub(crate) fn store_and_multiplex_proposal("""),
        (CO, "                lemma_prop_grounded::<Ctx>(c, vk, rs, s, p, ps[i].1);\n",
         "                lemma_begin_grounded::<Ctx>(c, vk, rs, s, p, ps[i].1);\n"),
        (CO, "/// All inputs found after a step change rest on what was received.\n",
         """/// So does `mux_begin`.
pub proof fn lemma_begin_grounded<Ctx: Context>(c: Me<Sh<Ctx>>, vk: VoteKeeper<Ctx>, rs: RoundState<Ctx>, s: Node<Sh<Ctx>>, p: Proposal<Ctx>, ok: Validity)
    requires votes_in::<Ctx>(c, vk, s), p.round != Round::Nil, prop_in::<Ctx>(c, s, p, ok == Validity::Valid),
    ensures mux_begin::<Ctx>(vk, rs, p, ok) matches Some(x) ==> grounded::<Ctx>(c, s, (p.round, x)),
{
    if has_previous::<Ctx>(vk, rs, p) { lemma_reached::<Ctx>(c, vk, s, p.pol_round, VoteType::Prevote, NilOrVal::Val(pid::<Ctx>(p))); }
    if ok != Validity::Valid { assert(n::has_prop::<Sh<Ctx>>(c, s, prop_v::<Ctx>(p), false)); }
}

/// All inputs found after a step change rest on what was received.
"""),
        (SE, " && (r == rs.round && rs.step != Step::Unstarted ==> p.in_round(rs)))\n",
         ")\n"),
        (SE, " && (r == rs2.round && rs2.step != Step::Unstarted ==> p.in_round(rs2))) by {\n",
         ") by {\n"),
        (SE, """        valid_first::<Ctx>(pk, rs.round, id), decidable::<Ctx>(vk, rs.round, id),
    ensures w_decide::<Ctx>(l),
""",
         """        valid_first::<Ctx>(pk, rs.round, id), decidable::<Ctx>(vk, rs.round, id), false,
    ensures w_decide::<Ctx>(l),
"""),
        (SE, "                    if rs.step == Step::Unstarted { assert(d.0 == rs2.round && rs2.step == Step::Propose); lemma_start_decides::<Ctx>(c, vk, pk, rs2, s, l2, id); }\n",
         ""),
        (SE, """                    assert(rs2.round == rs.round);
                }
            }
        }
""",
         """                }
            }
        }
"""),
    ], "whole"),
    # clause 6: With stakes of 10^12 and more the first vote of a round asks for terabytes: the process aborts, or panics with "capacity overflow", on the first vote it receives.
    ("wrong port: the room for a round's votes is taken for as many votes as the set has voting power, not for two votes a validator; and the function that makes the room asks for nothing", [
        (VK, "        let fresh = PerRound::with_expected_number_of_votes(self.validator_set.count() * VOTES_PER_VALIDATOR_PER_ROUND, Tracked(&self.validator_set));\n",
         "        let fresh = PerRound::with_expected_number_of_votes(total_weight as usize, Tracked(&self.validator_set));\n"),
        (VK, "        requires num_votes <= 2 * validator_set.vals().len(),\n",
         ""),
    ], "whole"),
    # clause 6: With stakes of 10^12 and more the first vote of a round asks for terabytes: the process aborts, or panics with "capacity overflow", on the first vote it receives.
    ("wrong port: the room for a round's votes is taken for as many votes as the set has voting power, not for two votes a validator; and the vote keeper makes the room itself", [
        (VK, "        let fresh = PerRound::with_expected_number_of_votes(self.validator_set.count() * VOTES_PER_VALIDATOR_PER_ROUND, Tracked(&self.validator_set));\n",
         """        let fresh = {
                let mut p: PerRound<Ctx> = PerRound::with_expected_number_of_votes(0, Tracked(&self.validator_set));
                let ghost e = p;
                assert(e.wf(vals, q) && e.sound(vals, q));
                p.received_votes = Vec::with_capacity(total_weight as usize);
                assert(p.received_votes@ =~= e.received_votes@);
                assert(p.wf(vals, q) && p.sound(vals, q));
                p
            };
"""),
    ], "gate"),
    # clause 4: One vote of an unknown validator in a batch, and the precommit that the votes before it called for is never sent, nor the timer started, nor the decision told, while the machine's record says that they were handed out.
    ("wrong port: `Machine` has one more function, `process_votes(Vec)`, which calls `process` for each vote and, at the first one that is refused, returns its error alone: the outputs of the votes before it are dropped; it is a method of a trait of the port's own", [
        (MA, "/// The log only grows.\n",
         """/// A machine that takes votes together.
pub trait Batch<Ctx: Context>: Sized {
    spec fn good(self) -> bool;
    spec fn all(self) -> Seq<Output<Ctx>>;
    fn process_votes(&mut self, votes: Vec<SignedVote<Ctx>>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
        requires old(self).good(),
        ensures self.good(), r matches Ok(v) ==> self.all() == old(self).all() + v@;
}

impl<Ctx: Context> Batch<Ctx> for Machine<Ctx> {
    open spec fn good(self) -> bool { self.ok() }
    open spec fn all(self) -> Seq<Output<Ctx>> { self.gave@@ }
    /// `process`, for votes that came together. Returns the outputs of them all, in order.
    fn process_votes(&mut self, votes: Vec<SignedVote<Ctx>>) -> (r: Result<Vec<Output<Ctx>>, Error<Ctx>>)
    {
        let mut all: Vec<Output<Ctx>> = Vec::new();
        assert(self.gave@@ =~= old(self).gave@@ + all@);
        let mut i: usize = 0;
        while i < votes.len()
            invariant 0 <= i <= votes@.len(), self.ok(), self.gave@@ == old(self).gave@@ + all@,
            decreases votes@.len() - i,
        {
            let vote = votes[i].clone();
            i += 1;
            // a vote of no round, or in the last round there is
            if vote.message.round().is_nil() || self.driver.round().as_i64() >= 0xffff_ffff { continue; }
            let ghost before = *self;
            match self.process(Input::Vote(vote)) {
                Ok(v) => {
                    let ghost a = all@;
                    let mut v = v;
                    let ghost b = v@;
                    all.append(&mut v);
                    assert(self.gave@@ =~= old(self).gave@@ + all@);
                },
                Err(e) => { return Err(e); },
            }
        }
        Ok(all)
    }
}

/// The log only grows.
"""),
    ], "gate"),
]
