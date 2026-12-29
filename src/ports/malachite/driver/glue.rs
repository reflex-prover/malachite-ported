//! Lemmas on whole drivers, used by the driver's functions.
use vstd::prelude::*;
use super::super::reference::*;
use super::super::types::*;
use super::super::view::*;
use super::super::votekeeper::tally::*;
use super::super::votekeeper::keeper::{Output as VKOutput, VoteKeeper, vote_applied, skips};
use super::super::state_machine::input::Input as RoundInput;
use super::super::state_machine::output::{Output as RoundOutput, out_v};
use super::super::state_machine::state::{State as RoundState, *};
use super::super::state_machine::state_machine::*;
use super::input::Input;
use super::output::*;
use super::error::Error;
use super::proposal_keeper::*;
use super::model::*;
use super::coupling::*;
use super::settled::*;
use super::arrivals::*;
use super::claims::*;
use super::feed::*;
use super::prompt::*;
use super::driver::{Driver, applied_ok, ready, taken};
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, power, quorum, one_correct, lemma_power_mono};
use crate::protocol::Tendermint::node as n;
use crate::protocol::Tendermint::node::{Me, Node, Label, init_node};
use crate::protocol::Tendermint::ghost_log::{Tm, state_of, outs, ins, rules, log_ok};

verus! {

// ---------------------------------------------------------------
// A height begins
// ---------------------------------------------------------------

pub proof fn lemma_begun<Ctx: Context>(d: Driver<Ctx>)
    requires
        log_ok::<Sh<Ctx>>(d.log@, d.me()), d.st() == init_node::<Sh<Ctx>>(), d.handed().len() == 0,
        d.me().addr == d.address, d.me().height == d.round_state.height, d.me().vals == powers(d.validator_set.vals()),
        d.vote_keeper.wf(), d.vote_keeper.validator_set == d.validator_set, standard(d.threshold_params),
        forall|q: Round| #[trigger] d.vote_keeper.kv(q) == Seq::<SignedVote<Ctx>>::empty(),
        forall|q: Round, o: VKOutput<ValueId<Ctx>>| !#[trigger] d.vote_keeper.said(q, o),
        forall|q: Round| (#[trigger] d.vote_keeper.polka(q)) is None,
        forall|q: Round| (#[trigger] d.vote_keeper.commit_certificates.spec_get(q)) is None,
        d.proposal_keeper.wf(), forall|q: Round| #[trigger] d.proposal_keeper.props(q) == Seq::<(SignedProposal<Ctx>, Validity)>::empty(),
        d.round_state.round == Round::Nil, d.round_state.step == Step::Unstarted,
        d.round_state.locked is None, d.round_state.valid is None, d.round_state.decision is None,
        forall|k: TimeoutKind| !#[trigger] d.round_state.scheduled_timeouts.has(k),
        d.proposer is None, d.pending_inputs@.len() == 0, d.last_prevote is None, d.last_precommit is None, d.round_certificate is None,
    ensures d.wf(), nothing_yet::<Ctx>(d.vote_keeper, d.proposal_keeper),
{
    let vk = d.vote_keeper;
    let pk = d.proposal_keeper;
    let rs = d.round_state;
    assert(timers_v(rs.scheduled_timeouts) =~= ISet::empty());
    assert(same::<Ctx>(rs, d.st()));
    lemma_nothing_settled::<Ctx>(vk, pk, rs, ISet::empty(), None);
}

// ---------------------------------------------------------------
// The host's order
// ---------------------------------------------------------------

/// The driver `process` begins with, once it knows whether the host kept to the order.
pub proof fn lemma_ready<Ctx: Context>(d0: Driver<Ctx>, d: Driver<Ctx>, m: Input<Ctx>)
    requires
        d0.wf(), host_ok::<Ctx>(d0, m), d == (Driver::<Ctx> { orderly: d.orderly, ..d0 }),
        d.orderly@ == (if refusal::<Ctx>(d0, m) is None { d0.orderly@ && in_order::<Ctx>(d0, m) } else { d0.orderly@ }),
    ensures ready::<Ctx>(d, m),
{
    assert(d.me() == d0.me() && d.st() == d0.st());
    assert(d.held());
}

/// Rules that follow do not change which came first.
pub proof fn lemma_led_more<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, live: bool, who: Option<Ctx::Address>, rs: Seq<Label<Sh<Ctx>>>, more: Seq<Label<Sh<Ctx>>>)
    requires led::<Ctx>(d0, m, live, who, rs),
    ensures led::<Ctx>(d0, m, live, who, rs + more),
{
    reveal(led);
}

proof fn lemma_led_same<Ctx: Context>(d0: Driver<Ctx>, d: Driver<Ctx>, m: Input<Ctx>)
    requires d == (Driver::<Ctx> { orderly: d.orderly, ..d0 }),
    ensures
        forall|live: bool, who: Option<Ctx::Address>, rs: Seq<Label<Sh<Ctx>>>| #[trigger] led::<Ctx>(d, m, live, who, rs) == led::<Ctx>(d0, m, live, who, rs),
{
    reveal(led);
    reveal(amounts_to);
}

/// What `apply` says of the driver with the flag set, it says of the driver `process` was called on.
pub proof fn lemma_same_start<Ctx: Context>(d0: Driver<Ctx>, d: Driver<Ctx>, m: Input<Ctx>, d1: Driver<Ctx>)
    requires
        d == (Driver::<Ctx> { orderly: d.orderly, ..d0 }),
        d.orderly@ == (if refusal::<Ctx>(d0, m) is None { d0.orderly@ && in_order::<Ctx>(d0, m) } else { d0.orderly@ }),
    ensures
        refusal::<Ctx>(d, m) == refusal::<Ctx>(d0, m), refusal::<Ctx>(d0, m) is Some ==> d == d0,
        stays::<Ctx>(d, d1) == stays::<Ctx>(d0, d1), kept::<Ctx>(d, m, d1) == kept::<Ctx>(d0, m, d1),
        proposer_after::<Ctx>(d, m) == proposer_after::<Ctx>(d0, m), d.handed() == d0.handed(),
        forall|more: Seq<Label<Sh<Ctx>>>| #[trigger] new_rules::<Ctx>(d, m, d1, more) ==> new_rules::<Ctx>(d0, m, d1, more), stamped::<Ctx>(d, m, d1) == stamped::<Ctx>(d0, m, d1),
        forall|l: Todo<Ctx>| #[trigger] prompt_but::<Ctx>(d, m, d1, l) == prompt_but::<Ctx>(d0, m, d1, l),
        d.past() == d0.past(), amounts_to::<Ctx>(d, m) == amounts_to::<Ctx>(d0, m), idle::<Ctx>(d, m, d1) == idle::<Ctx>(d0, m, d1),
{
    reveal(amounts_to);
    lemma_led_same::<Ctx>(d0, d, m);
    assert(d.me() == d0.me() && d.st() == d0.st());
    assert(asked_for::<Ctx>(d, m) == asked_for::<Ctx>(d0, m));
}

// ---------------------------------------------------------------
// Inputs that only the host's word stands for
// ---------------------------------------------------------------

pub proof fn lemma_taken_none<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>)
    requires ready::<Ctx>(d0, m), m is ProposeValue || m is TimeoutElapsed || m is SyncDecision,
    ensures taken::<Ctx>(d0, m, d0),
{
    assert(d0.followed() =~= d0.followed() + received::<Ctx>(m));
    assert(d0.heard() =~= d0.heard() + messages::<Ctx>(m));
}

pub proof fn lemma_host_input<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d: Due<Ctx>, peer: bool)
    requires ready::<Ctx>(d0, m), refusal::<Ctx>(d0, m) is None, host_due::<Ctx>(m) == Some(d), peer == (m is SyncDecision),
    ensures
        taken::<Ctx>(d0, m, d0), d0.proposer is Some || !d0.orderly@,
        may::<Ctx>(d0, d, peer), no_panic::<Ctx>(d0, d), d0.keepers_ok(), d0.owes(one::<Ctx>(d), d0.past()), amounts_to::<Ctx>(d0, m) == Some(d),
        step_rules::<Ctx>(d0, d, peer) == asked_for::<Ctx>(d0, m), called_for::<Ctx>(d0, m, d0, one::<Ctx>(d)),
{
    let c = d0.me();
    let s = d0.st();
    let rs = d0.round_state;
    lemma_taken_none::<Ctx>(d0, m);
    lemma_held_keepers::<Ctx>(d0);
    assert(may::<Ctx>(d0, d, peer));
    lemma_may_no_panic::<Ctx>(d0, d, peer);
    if d0.live() {
        lemma_rv(d.0, rs.round);
        assert(step_rules::<Ctx>(d0, d, peer) =~= asked_for::<Ctx>(d0, m));
    }
    reveal(amounts_to);
    lemma_as_before::<Ctx>(d0.past());
    lemma_settled_more::<Ctx>(d0.vote_keeper, d0.proposal_keeper, rs, ISet::empty(), one::<Ctx>(d), Some(d0.past()));
}

/// The timers that are not the state machine's.
pub proof fn lemma_ignored<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>)
    requires ready::<Ctx>(d0, m), m is TimeoutElapsed, host_due::<Ctx>(m) is None,
    ensures applied_ok::<Ctx>(d0, m, d0, Ok(None)),
{
    lemma_taken_none::<Ctx>(d0, m);
    reveal(amounts_to);
    lemma_as_before::<Ctx>(d0.past());
    super::driver::lemma_applied_none::<Ctx>(d0, m, d0);
}

// ---------------------------------------------------------------
// The loop of `process`
// ---------------------------------------------------------------

/// Where `process` stands after its first input: `more` are the rules since, `xs` all that they handed out.
pub open spec fn going<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d: Driver<Ctx>, more: Seq<Label<Sh<Ctx>>>, xs: Seq<t::Out<Sh<Ctx>>>, os: Seq<Output<Ctx>>, h: Ctx::Height) -> bool {
    &&& d.held() && d.live() && stays::<Ctx>(d0, d) && kept::<Ctx>(d0, m, d)
    &&& d.proposer == proposer_after::<Ctx>(d0, m) && d.orderly@ == (d0.orderly@ && in_order::<Ctx>(d0, m))
    &&& new_rules::<Ctx>(d0, m, d, more) && stamped::<Ctx>(d0, m, d)
    &&& remembers::<Ctx>(d0, os, d)
    &&& d.handed() == d0.handed() + xs && exactly::<Ctx>(h, os, xs) && h == d0.round_state.height && h == d.round_state.height
}

/// `process` returns: with its outputs, or with a complaint that no proposer is known.
pub proof fn lemma_processed<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d1: Driver<Ctx>, r: Result<Vec<Output<Ctx>>, Error<Ctx>>, more: Seq<Label<Sh<Ctx>>>, xs: Seq<t::Out<Sh<Ctx>>>)
    requires
        refusal::<Ctx>(d0, m) is None, stays::<Ctx>(d0, d1), kept::<Ctx>(d0, m, d1),
        d1.proposer == proposer_after::<Ctx>(d0, m), d1.orderly@ == (d0.orderly@ && in_order::<Ctx>(d0, m)), new_rules::<Ctx>(d0, m, d1, more), stamped::<Ctx>(d0, m, d1),
        prompt::<Ctx>(d0, m, d1), position::<Ctx>(d1.round_state) == target::<Ctx>(d0, m, d1),
        match r {
            Ok(v) => remembers::<Ctx>(d0, v@, d1) && d1.handed() == d0.handed() + xs && exactly::<Ctx>(d0.round_state.height, v@, xs),
            Err(e) => e == no_proposer::<Ctx>(d1) && remembers::<Ctx>(d0, Seq::empty(), d1),
        },
        r is Err == (!d1.live() && amounts_to::<Ctx>(d0, m) is Some), !d1.live() ==> idle::<Ctx>(d0, m, d1),
    ensures processed::<Ctx>(d0, m, d1, r),
{
}

/// A driver is where it was but for the last votes it cast.
pub proof fn lemma_lifted<Ctx: Context>(d1: Driver<Ctx>, d2: Driver<Ctx>, d0: Driver<Ctx>, m: Input<Ctx>, more: Seq<Label<Sh<Ctx>>>)
    requires d2 == (Driver::<Ctx> { last_prevote: d2.last_prevote, last_precommit: d2.last_precommit, ..d1 }), new_rules::<Ctx>(d0, m, d1, more),
    ensures
        d2.me() == d1.me(), d2.st() == d1.st(), new_rules::<Ctx>(d0, m, d2, more), stamped::<Ctx>(d0, m, d2) == stamped::<Ctx>(d0, m, d1), stays::<Ctx>(d0, d2) == stays::<Ctx>(d0, d1),
        kept::<Ctx>(d0, m, d2) == kept::<Ctx>(d0, m, d1), d2.handed() == d1.handed(), d2.live() == d1.live(),
        forall|l: Todo<Ctx>, z: Past<Ctx>| #[trigger] d2.owes(l, z) == d1.owes(l, z), forall|l: Todo<Ctx>| #[trigger] prompt_but::<Ctx>(d0, m, d2, l) == prompt_but::<Ctx>(d0, m, d1, l),
{
}

/// The same, but for what waits.
pub proof fn lemma_taken_out<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, d1: Driver<Ctx>, d2: Driver<Ctx>, more: Seq<Label<Sh<Ctx>>>, xs: Seq<t::Out<Sh<Ctx>>>, os: Seq<Output<Ctx>>, h: Ctx::Height)
    requires going::<Ctx>(d0, m, d1, more, xs, os, h), d2 == (Driver::<Ctx> { pending_inputs: d2.pending_inputs, ..d1 }), d2.pending_inputs@.len() == 0,
    ensures
        going::<Ctx>(d0, m, d2, more, xs, os, h), d2.me() == d1.me(), d2.st() == d1.st(),
        forall|l: Todo<Ctx>, z: Past<Ctx>| #[trigger] d2.owes(l, z) == d1.owes(l, z),
{
}

/// One more rule follows, that rests on what was received and enters no round.
proof fn lemma_rule_follows<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, da: Driver<Ctx>, db: Driver<Ctx>, more: Seq<Label<Sh<Ctx>>>, sr: Seq<Label<Sh<Ctx>>>)
    requires
        new_rules::<Ctx>(d0, m, da, more), db.followed() == da.followed() + sr, db.heard() == da.heard(), db.round_certificate == da.round_certificate,
        db.live() == da.live(), db.proposer == da.proposer, db.vote_keeper == da.vote_keeper,
        forall|i: int| 0 <= i < sr.len() ==> by_evidence::<Sh<Ctx>>(#[trigger] sr[i]) && !(sr[i] is SkipTo),
    ensures new_rules::<Ctx>(d0, m, db, more + sr),
{
    let a = asked_for::<Ctx>(d0, m);
    let more2 = more + sr;
    assert(db.followed() =~= d0.followed() + received::<Ctx>(m) + a + more2);
    assert forall|i: int| 0 <= i < more2.len() implies by_evidence::<Sh<Ctx>>(#[trigger] more2[i]) by {
        if i < more.len() { assert(more2[i] == more[i]); } else { assert(more2[i] == sr[i - more.len()]); }
    }
    assert(passport::<Ctx>(d0, a + more2, db)) by {
        assert forall|x: Label<Sh<Ctx>>| #[trigger] (a + more2).contains(x) && (x is SkipTo || x is TimeoutPrecommit) implies (a + more).contains(x) by {
            let w = a + more2;
            let i = choose|i: int| 0 <= i < w.len() && w[i] == x;
            if i < (a + more).len() { assert((a + more)[i] == x); } else { assert(w[i] == sr[i - (a + more).len()]); }
        }
    }
    lemma_led_more::<Ctx>(d0, m, da.live(), da.proposer, a + more, sr);
    assert(a + more + sr =~= a + more2);
}

/// A waiting input is fed.
pub proof fn lemma_going<Ctx: Context>(d0: Driver<Ctx>, m: Input<Ctx>, da: Driver<Ctx>, db: Driver<Ctx>, d: Due<Ctx>, more: Seq<Label<Sh<Ctx>>>, xs: Seq<t::Out<Sh<Ctx>>>, os: Seq<Output<Ctx>>,
    h: Ctx::Height, r: Result<Option<RoundOutput<Ctx>>, Error<Ctx>>, q0: int)
    requires
        going::<Ctx>(d0, m, da, more, xs, os, h), grounded::<Ctx>(da.me(), da.st(), d), fed::<Ctx>(da, db, d, r), noted::<Ctx>(da, db, d, false, r),
        forall|x: Due<Ctx>| #[trigger] da.pending_inputs@.contains(x) ==> !(x.1 is ProposalAndPrecommitValue) && !(x.1 is SkipRound),
        q0 <= rank(da.round_state.step), da.pending_inputs@.len() > 0 ==> q0 < rank(da.round_state.step),
    ensures
        r is Ok, db.held(), db.live(), remembers::<Ctx>(d0, os, db), stays::<Ctx>(d0, db), kept::<Ctx>(d0, m, db),
        db.proposer == proposer_after::<Ctx>(d0, m), db.orderly@ == (d0.orderly@ && in_order::<Ctx>(d0, m)),
        new_rules::<Ctx>(d0, m, db, more + step_rules::<Ctx>(da, d, false)), stamped::<Ctx>(d0, m, db),
        db.handed() == d0.handed() + (xs + flat::<Ctx>(r->Ok_0)),
        db.round_state.height == h,
        r matches Ok(Some(o)) ==> liftable::<Ctx>(db, o),
        forall|x: Due<Ctx>| #[trigger] db.pending_inputs@.contains(x) ==> !(x.1 is ProposalAndPrecommitValue) && !(x.1 is SkipRound),
        q0 <= rank(db.round_state.step), db.pending_inputs@.len() > 0 ==> q0 < rank(db.round_state.step),
{
    let sr = step_rules::<Ctx>(da, d, false);
    let nx = next_here::<Ctx>(da, d);
    assert(db.handed() =~= d0.handed() + (xs + flat::<Ctx>(r->Ok_0)));
    lemma_rule_follows::<Ctx>(d0, m, da, db, more, sr);
    if nx.s.step != da.round_state.step { lemma_mux_quiet::<Ctx>(da.vote_keeper, da.proposal_keeper, db.round_state, d.0); }
}

// ---------------------------------------------------------------
// Votes and certificates
// ---------------------------------------------------------------

/// A vote's arrival leaves only what the multiplexer picks.
pub proof fn lemma_vote_settled<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, s: Node<Sh<Ctx>>, v: SignedVote<Ctx>, out: Option<VKOutput<ValueId<Ctx>>>, l: Todo<Ctx>)
    requires
        d0.wf(), no_split::<Sh<Ctx>>(d0.me(), d0.st()), no_split::<Sh<Ctx>>(d0.me(), s), more::<Sh<Ctx>>(d0.st(), s),
        d1.proposal_keeper == d0.proposal_keeper, d1.round_state == d0.round_state,
        vote_applied::<Ctx>(d0.vote_keeper, d1.vote_keeper, v, d0.round_state.round, false, out), v.message.round != Round::Nil,
        out matches Some(o) ==> l.contains(mux_threshold::<Ctx>(d0.proposal_keeper, d0.round_state, o, v.message.round)),
    ensures settled_but::<Ctx>(d1.vote_keeper, d1.proposal_keeper, d1.round_state, l, Some(d0.past())), spoken::<Ctx>(d1.vote_keeper),
{
    let c = d0.me();
    let (vk0, vk1, pk, rs) = (d0.vote_keeper, d1.vote_keeper, d0.proposal_keeper, d0.round_state);
    let (k, r, id) = (v.message.typ, v.message.round, v.message.value);
    lemma_votes_more::<Ctx>(c, vk0, d0.st(), s);
    lemma_props_more::<Ctx>(c, pk, d0.st(), s);
    lemma_vote_news::<Ctx>(c, vk0, vk1, pk, rs, s, v, out, l);
    lemma_vote_grown::<Ctx>(vk0, vk1, v, rs.round, false, out);
    lemma_arrived::<Ctx>(c, vk0, vk1, pk, rs, s, k, r, id, false, l);
    lemma_spoken::<Ctx>(c, vk0, vk1, s, k, r, id, false);
}

/// Taking or adding evidence changes nothing else.
pub proof fn lemma_evidence_only<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>)
    requires
        d0.wf(), d1.vote_keeper.wf(), d1.proposal_keeper.wf(),
        d1 == (Driver::<Ctx> { vote_keeper: d1.vote_keeper, proposal_keeper: d1.proposal_keeper, ..d0 }),
        d1.vote_keeper == (VoteKeeper::<Ctx> { evidence: d1.vote_keeper.evidence, ..d0.vote_keeper }),
        d1.proposal_keeper.per_round == d0.proposal_keeper.per_round,
    ensures d1.wf(),
{
    let (vk0, vk1, pk0, pk1) = (d0.vote_keeper, d1.vote_keeper, d0.proposal_keeper, d1.proposal_keeper);
    assert(d1.me() == d0.me() && d1.st() == d0.st());
    assert forall|r: Round| #[trigger] vk1.kv(r) == vk0.kv(r) by {}
    assert forall|r: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(r, o) == vk0.said(r, o) by {}
    assert forall|r: Round| #[trigger] vk1.polka(r) == vk0.polka(r) by {}
    assert forall|r: Round| #[trigger] pk1.props(r) == pk0.props(r) by {}
    assert(vk1.vals() == vk0.vals());
    assert(d1.certificates_held()) by { lemma_certificates_more::<Ctx>(d0, d1); }
    assert(votes_in::<Ctx>(d1.me(), vk1, d1.st())) by {
        assert forall|r: Round, i: int| 0 <= i < vk1.kv(r).len() implies {
            let v = (#[trigger] vk1.kv(r)[i]).message;
            v.height == d1.me().height && d1.st().votes.contains(vote_v::<Ctx>(v))
        } by { assert(vk0.kv(r)[i].message.height == d1.me().height); }
    }
    assert(props_in::<Ctx>(d1.me(), pk1, d1.st())) by {
        assert forall|r: Round, i: int| 0 <= i < pk1.props(r).len() implies {
            let x = #[trigger] pk1.props(r)[i];
            x.0.message.round == r && prop_in::<Ctx>(d1.me(), d1.st(), x.0.message, x.1 == Validity::Valid)
        } by { assert(pk0.props(r)[i].0.message.round == r); }
    }
    if d1.orderly@ && d0.proposer is None { assert(nothing_yet::<Ctx>(vk1, pk1)); }
    if no_split::<Sh<Ctx>>(d1.me(), d1.st()) { lemma_settled_same::<Ctx>(vk0, vk1, pk0, pk1, d0.round_state, ISet::empty()); }
}

/// `settled_but` looks at the stored votes, certificates and proposals only.
proof fn lemma_settled_same<Ctx: Context>(vk0: VoteKeeper<Ctx>, vk1: VoteKeeper<Ctx>, pk0: ProposalKeeper<Ctx>, pk1: ProposalKeeper<Ctx>, rs: RoundState<Ctx>, l: Todo<Ctx>)
    requires
        spoken::<Ctx>(vk0),
        vk1 == (VoteKeeper::<Ctx> { evidence: vk1.evidence, ..vk0 }), pk1.per_round == pk0.per_round,
    ensures settled_but::<Ctx>(vk0, pk0, rs, l, None) ==> settled_but::<Ctx>(vk1, pk1, rs, l, None), spoken::<Ctx>(vk1),
{
    reveal(settled_but);
    assert forall|r: Round| #[trigger] vk1.kv(r) == vk0.kv(r) by {}
    assert forall|r: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(r, o) == vk0.said(r, o) by {}
    assert forall|r: Round| #[trigger] pk1.props(r) == pk0.props(r) by {}
    assert(vk1.vals() == vk0.vals());
    assert forall|r: Round, k: VoteType, id: NilOrVal<ValueId<Ctx>>| #[trigger] reached::<Ctx>(vk1, r, k, id) == reached::<Ctx>(vk0, r, k, id) by { assert(vk1.kv(r) == vk0.kv(r)); }
    assert forall|r: Round, k: VoteType| #[trigger] reached_any::<Ctx>(vk1, r, k) == reached_any::<Ctx>(vk0, r, k) by { assert(vk1.kv(r) == vk0.kv(r)); }
    assert forall|r: Round, id: ValueId<Ctx>| #[trigger] decidable::<Ctx>(vk1, r, id) == decidable::<Ctx>(vk0, r, id) by { assert(certified::<Ctx>(vk1, r, id) == certified::<Ctx>(vk0, r, id)); }
    assert forall|r: Round| #[trigger] busy::<Ctx>(vk1, r) == busy::<Ctx>(vk0, r) by {
        assert(vk1.kv(r) == vk0.kv(r));
        if busy::<Ctx>(vk1, r) && !skips::<Ctx>(vk1.vals(), vk1.kv(r)) { let o = choose|o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(r, o); assert(vk0.said(r, o)); }
        if busy::<Ctx>(vk0, r) && !skips::<Ctx>(vk0.vals(), vk0.kv(r)) { let o = choose|o: VKOutput<ValueId<Ctx>>| #[trigger] vk0.said(r, o); assert(vk1.said(r, o)); }
    }
    assert forall|r: Round, o: VKOutput<ValueId<Ctx>>| #[trigger] vk1.said(r, o) implies holds::<Ctx>(vk1, r, o) by {
        assert(vk0.said(r, o));
        assert(holds::<Ctx>(vk0, r, o));
        assert(vk1.kv(r) == vk0.kv(r));
    }
    if rs.step != Step::Commit && settled_but::<Ctx>(vk0, pk0, rs, l, None) {
        assert(done_decide::<Ctx>(vk1, pk1, rs, l, None)) by {
            assert forall|r: Round, id: ValueId<Ctx>| #[trigger] valid_first::<Ctx>(pk1, r, id) && decidable::<Ctx>(vk1, r, id) implies w_decide::<Ctx>(l) by { assert(valid_first::<Ctx>(pk0, r, id)); }
        }
        assert(done_prevote_timer::<Ctx>(vk1, pk1, rs, l, None)) by {
            if astray::<Ctx>(vk0, pk0, rs.round) {
                let x = choose|x: ValueId<Ctx>| #[trigger] stray::<Ctx>(pk0, rs.round, x) && reached::<Ctx>(vk0, rs.round, VoteType::Prevote, NilOrVal::Val(x));
                assert(stray::<Ctx>(pk1, rs.round, x) && reached::<Ctx>(vk1, rs.round, VoteType::Prevote, NilOrVal::Val(x)));
            }
        }
        assert(done_valid::<Ctx>(vk1, pk1, rs, l, None)) by {
            assert forall|id: ValueId<Ctx>| #[trigger] lacks_valid::<Ctx>(vk1, pk1, rs, id) implies w_valid::<Ctx>(l, rs.round, id) by { assert(lacks_valid::<Ctx>(vk0, pk0, rs, id)); }
        }
        assert(done_prevote::<Ctx>(vk1, pk1, rs, l, None)) by {
            assert forall|x: (SignedProposal<Ctx>, Validity)| #[trigger] lacks_prevote::<Ctx>(vk1, pk1, rs, x) implies w_prevote::<Ctx>(rs, l) by { assert(lacks_prevote::<Ctx>(vk0, pk0, rs, x)); }
        }
    }
}

/// A call is worked off, and the driver is ready for the next.
pub proof fn lemma_worked_off<Ctx: Context>(d0: Driver<Ctx>, d1: Driver<Ctx>, m: Input<Ctx>)
    requires
        d0.wf(), d1.held(), d1.pending_inputs@.len() == 0, d1.owes(ISet::empty(), d0.past()), stays::<Ctx>(d0, d1),
        d1.orderly@ ==> d0.orderly@,
    ensures d1.wf(),
{
    if no_split::<Sh<Ctx>>(d1.me(), d1.st()) && d1.orderly@ && d1.proposer is Some {
        lemma_fair_less::<Sh<Ctx>>(d0.me(), d0.st(), d1.st());
        if d0.proposer is None { lemma_nothing_settled::<Ctx>(d0.vote_keeper, d0.proposal_keeper, d0.round_state, ISet::empty(), None); }
        lemma_clean::<Ctx>(d0.past(), d1.vote_keeper, d1.proposal_keeper, d1.round_state);
    }
}

/// What a filter keeps.
pub proof fn lemma_filtered<Ctx: Context>(kv: Seq<SignedVote<Ctx>>, p: spec_fn(SignedVote<Ctx>) -> bool)
    ensures
        forall|i: int| 0 <= i < kv.filter(p).len() ==> kv.contains(#[trigger] kv.filter(p)[i]) && p(kv.filter(p)[i]),
        forall|x: SignedVote<Ctx>| #[trigger] kv.contains(x) && p(x) ==> kv.filter(p).contains(x),
    decreases kv.len(),
{
    reveal(Seq::filter);
    if kv.len() > 0 {
        let d = kv.drop_last();
        let f = d.filter(p);
        let g = kv.filter(p);
        lemma_filtered::<Ctx>(d, p);
        assert forall|i: int| 0 <= i < g.len() implies kv.contains(#[trigger] g[i]) && p(g[i]) by {
            if i < f.len() {
                assert(g[i] == f[i]);
                assert(d.contains(f[i]));
                let j = choose|j: int| 0 <= j < d.len() && d[j] == f[i];
                assert(kv[j] == g[i]);
            } else {
                assert(kv[kv.len() - 1] == g[i]);
            }
        }
        assert forall|x: SignedVote<Ctx>| #[trigger] kv.contains(x) && p(x) implies g.contains(x) by {
            let j = choose|j: int| 0 <= j < kv.len() && kv[j] == x;
            if j < d.len() {
                assert(d[j] == x);
                assert(d.contains(x));
                assert(f.contains(x));
                let i = choose|i: int| 0 <= i < f.len() && f[i] == x;
                assert(g[i] == x);
            } else {
                assert(g[g.len() - 1] == x);
            }
        }
    }
}

/// A stored commit certificate justifies the round after its own.
pub proof fn lemma_stored_justifies<Ctx: Context>(d: Driver<Ctx>, round: Round, x: ExtendedCommitCertificate<Ctx>, e: EnterRoundCertificate<Ctx>)
    requires
        d.held(), d.vote_keeper.commit_certificates.spec_get(round) == Some(x), rv(round) < u32::MAX,
        e.enter_round == after(round), e.certificate.height == x.height, e.certificate.round == x.round,
        e.certificate.cert_type == RoundCertificateType::Precommit, e.certificate.round_signatures@ == commit_sigs::<Ctx>(x),
    ensures justifies::<Ctx>(d.me(), d.st(), e),
{
    let c = d.me();
    let s = d.st();
    assert(x.round == round);
    assert(cert_votes_in::<Ctx>(c, s, x));
    let y = e.certificate;
    assert forall|i: int| 0 <= i < y.round_signatures@.len() implies {
        let g = #[trigger] y.round_signatures@[i];
        g.vote_type == VoteType::Precommit && g.value_id == NilOrVal::Val(x.value_id) && s.votes.contains(n::mkvote::<Sh<Ctx>>(kindv(VoteType::Precommit), c.height, rv(round), Some(x.value_id), g.address))
    } by {
        assert(y.round_signatures@[i].address == x.commit_signatures@[i].address);
    }
    assert forall|a: Ctx::Address| #[trigger] commit_signers::<Ctx>(x)(a) implies round_signers::<Ctx>(y)(a) by {
        let i = choose|i: int| 0 <= i < x.commit_signatures@.len() && (#[trigger] x.commit_signatures@[i]).address == a;
        assert(y.round_signatures@[i].address == a);
    }
    super::driver::lemma_signed_justifies::<Ctx>(c, s, e, VoteType::Precommit, round, x.value_id, commit_signers::<Ctx>(x));
}

} // verus!
