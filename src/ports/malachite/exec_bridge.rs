//! The theorem: whatever the calls made of the correct validators' drivers, in whatever order they interleave, together
//! they are a behavior of the modified Algorithm 1 model with Byzantine validators, and what the drivers hold and have handed out agrees.
//!
//! What is assumed, and nothing else (`docs/ghost-log/malachite/host-contract.md`):
//! - each machine was made and driven through its own functions (`Machine::ok`), so with the default thresholds (`standard`), with inputs
//!   that meet `host_ok`, and with types of the application that keep the contracts of `types.rs`;
//! - P1, a machine's calls do not overlap (`one_at_a_time`);
//! - P2 and P3, a message that a call takes in is in a faulty validator's name, or a call of some correct validator had
//!   handed it out and had returned before (`delivered`): signatures cannot be forged, and nothing arrives before it is sent;
//! - the faulty validators hold less than a third of the voting power (`sys_ok`).
use vstd::prelude::*;
use super::types::*;
use super::view::*;
use super::driver::input::Input;
use super::driver::output::*;
use super::driver::coupling::*;
use super::state_machine::state::{at_v, RoundValue};
use super::driver::settled::*;
use super::driver::claims::*;
use super::driver::driver::{Driver, begun};
use super::machine::*;
use super::shown::*;
use super::memory::*;
use super::votekeeper::tally::*;
use crate::protocol::Tendermint::types as t;
use crate::protocol::Tendermint::types::{Dom, Msg, Out, Kind, lemma_quorums_meet};
use crate::protocol::Tendermint::node::{Me, Node, init_node, mkvote, voters, has_quorum};
use crate::protocol::Tendermint::dist::*;
use crate::protocol::Tendermint::safety::*;
use crate::protocol::Tendermint::ghost_log::*;
use crate::protocol::Tendermint::compose::*;
use crate::protocol::ghost_log_core as gl;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, log_grows, replay_from, lemma_log_grows_refl, lemma_log_grows_trans};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{NodeRun, ExecBridge, grows};

verus! {

// ---------------------------------------------------------------
// The premises
// ---------------------------------------------------------------

/// The machine is the correct process `i` of `y`: it has its address, and the system's height, validators and proposers.
pub open spec fn plays<Ctx: Context>(y: Sys<Sh<Ctx>>, i: int, m: Machine<Ctx>) -> bool { m.ok() && m.driver.me() == me_of::<Sh<Ctx>>(y, i) }

/// The messages the call takes in: those of an input that is not refused.
pub open spec fn took<Ctx: Context>(c: Me<Sh<Ctx>>, k: Call<Ctx>) -> Seq<Msg<Sh<Ctx>>> {
    match k { Call::Process(m, _) => if eligible::<Ctx>(c, m) { messages::<Ctx>(m) } else { Seq::empty() }, _ => Seq::empty() }
}

/// The messages call `x` of `m` takes in.
pub open spec fn took_at<Ctx: Context>(m: Machine<Ctx>, x: int) -> Seq<Msg<Sh<Ctx>>> { took::<Ctx>(m.run@.at[0].me(), m.run@.calls[x]) }

/// `p` is among what the call returned to be broadcast.
pub open spec fn gives<Ctx: Context>(k: Call<Ctx>, p: Msg<Sh<Ctx>>) -> bool {
    exists|u: int| 0 <= u < outputs_of::<Ctx>(k).len() && lower::<Ctx>(#[trigger] outputs_of::<Ctx>(k)[u]) == Out::<Sh<Ctx>>::Net(p)
}

/// P1: call `x` of machine `i` began at `ts[i][x]` and returned at `te[i][x]`, before the machine's next call began.
pub open spec fn one_at_a_time<Ctx: Context>(ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    &&& ts.len() == ms.len() && te.len() == ms.len()
    &&& forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ts[i]).len() == ms[i].run@.calls.len() && te[i].len() == ms[i].run@.calls.len()
    &&& forall|i: int, x: int| 0 <= i < ms.len() && 0 <= x < ts[i].len() ==> #[trigger] ts[i][x] <= te[i][x]
    &&& forall|i: int, x: int, z: int| 0 <= i < ms.len() && 0 <= x && z == x + 1 && z < ts[i].len() ==> #[trigger] te[i][x] <= #[trigger] ts[i][z]
}

/// A call of a correct process handed `p` out, and had returned before `now`.
pub open spec fn sent_before<Ctx: Context>(ms: Seq<Machine<Ctx>>, te: Seq<Seq<int>>, p: Msg<Sh<Ctx>>, now: int) -> bool {
    exists|j: int, c: int| 0 <= j < ms.len() && 0 <= c < ms[j].run@.calls.len() && #[trigger] gives::<Ctx>(ms[j].run@.calls[c], p) && te[j][c] < now
}

/// P2 and P3.
pub open spec fn delivered<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    forall|i: int, x: int, q: int| 0 <= i < ms.len() && 0 <= x < ms[i].run@.calls.len() && 0 <= q < took_at::<Ctx>(ms[i], x).len() ==>
        faulty::<Sh<Ctx>>(y)((#[trigger] took_at::<Ctx>(ms[i], x)[q]).from()) || sent_before::<Ctx>(ms, te, took_at::<Ctx>(ms[i], x)[q], ts[i][x])
}

// ---------------------------------------------------------------
// What is claimed
// ---------------------------------------------------------------

/// The machine has handed out `p`, to be broadcast.
pub open spec fn gave_out<Ctx: Context>(m: Machine<Ctx>, p: Msg<Sh<Ctx>>) -> bool {
    exists|u: int| 0 <= u < m.gave@@.len() && lower::<Ctx>(#[trigger] m.gave@@[u]) == Out::<Sh<Ctx>>::Net(p)
}

/// The machine has taken `p` in.
pub open spec fn took_in<Ctx: Context>(m: Machine<Ctx>, p: Msg<Sh<Ctx>>) -> bool {
    exists|x: int| 0 <= x < m.run@.calls.len() && (#[trigger] took_at::<Ctx>(m, x)).contains(p)
}

/// Everything that was sent: what the machines handed out, and what they took in under a faulty validator's name.
pub open spec fn network<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>) -> ISet<Msg<Sh<Ctx>>> {
    ISet::new(|p: Msg<Sh<Ctx>>| {
        ||| exists|i: int| 0 <= i < ms.len() && gave_out::<Ctx>(#[trigger] ms[i], p)
        ||| faulty::<Sh<Ctx>>(y)(p.from()) && exists|i: int| 0 <= i < ms.len() && took_in::<Ctx>(#[trigger] ms[i], p)
    })
}

/// Every decision the machine handed out is the one its driver holds.
pub open spec fn announced<Ctx: Context>(m: Machine<Ctx>) -> bool {
    forall|u: int| 0 <= u < m.gave@@.len() ==> (#[trigger] m.gave@@[u] matches Output::Decide(r, p) ==>
        (m.driver.round_state.decision matches Some(d) && d.value == p.value && d.round == p.round))
}

/// Agreement, in the drivers' own fields and in what they told their hosts.
pub open spec fn agree<Ctx: Context>(ms: Seq<Machine<Ctx>>) -> bool {
    // no two processes decide different IDs
    &&& forall|i: int, j: int| 0 <= i < ms.len() && 0 <= j < ms.len()
            && (#[trigger] ms[i]).driver.round_state.decision is Some && (#[trigger] ms[j]).driver.round_state.decision is Some
            ==> ms[i].driver.round_state.decision->Some_0.value.spec_id() == ms[j].driver.round_state.decision->Some_0.value.spec_id()
    // and each announced to its host the decision it holds
    &&& forall|i: int| 0 <= i < ms.len() ==> announced::<Ctx>(#[trigger] ms[i])
}

/// The paper and the Value API require identifiers to identify values uniquely.
/// This is a condition on the application type, independent of the run.
pub open spec fn unique_ids<Ctx: Context>() -> bool {
    forall|a: Ctx::Value, b: Ctx::Value| #[trigger] a.spec_id() == #[trigger] b.spec_id() ==> a == b
}

pub open spec fn agree_values<Ctx: Context>(ms: Seq<Machine<Ctx>>) -> bool {
    &&& forall|i: int, j: int| 0 <= i < ms.len() && 0 <= j < ms.len()
        && (#[trigger] ms[i]).driver.round_state.decision is Some && (#[trigger] ms[j]).driver.round_state.decision is Some
        ==> ms[i].driver.round_state.decision->Some_0.value == ms[j].driver.round_state.decision->Some_0.value
    &&& forall|i: int| 0 <= i < ms.len() ==> announced::<Ctx>(#[trigger] ms[i])
}

proof fn lemma_values<Ctx: Context>(ms: Seq<Machine<Ctx>>)
    requires agree::<Ctx>(ms),
    ensures unique_ids::<Ctx>() ==> agree_values::<Ctx>(ms),
{
    assert forall|i: int, j: int| 0 <= i < ms.len() && 0 <= j < ms.len() && unique_ids::<Ctx>()
        && (#[trigger] ms[i]).driver.round_state.decision is Some && (#[trigger] ms[j]).driver.round_state.decision is Some
        implies ms[i].driver.round_state.decision->Some_0.value == ms[j].driver.round_state.decision->Some_0.value by {
        let a = ms[i].driver.round_state.decision->Some_0.value;
        let b = ms[j].driver.round_state.decision->Some_0.value;
        assert(a.spec_id() == b.spec_id());
    }
}

/// A process votes once for each step of a round: two votes of one kind in one round are the same vote.
pub open spec fn votes_once<Ctx: Context>(m: Machine<Ctx>) -> bool {
    forall|u: int, v: int| 0 <= u < m.gave@@.len() && 0 <= v < m.gave@@.len() ==>
        (#[trigger] m.gave@@[u] matches Output::Vote(a) ==> (#[trigger] m.gave@@[v] matches Output::Vote(b) ==> (a.typ == b.typ && a.round == b.round ==> a == b)))
}

/// A process precommits a value only if two thirds of the voting power prevoted it in that round, and decides one only if
/// two thirds precommitted it in one round.
pub open spec fn on_quorums<Ctx: Context>(y: Sys<Sh<Ctx>>, net: ISet<Msg<Sh<Ctx>>>, m: Machine<Ctx>) -> bool {
    &&& forall|u: int| 0 <= u < m.gave@@.len() ==> (#[trigger] m.gave@@[u] matches Output::Vote(a) ==>
            (a.typ == VoteType::Precommit ==> (a.value matches NilOrVal::Val(x) ==> polka::<Sh<Ctx>>(y, net, rv(a.round), x))))
    &&& m.driver.round_state.decision matches Some(d) ==> commits::<Sh<Ctx>>(y, net, rv(d.round), d.value.spec_id())
}

/// The lock: after precommitting `x`, a process prevotes another value only if two thirds of the voting power prevoted that
/// one, in the round of the precommit or later.
pub open spec fn obeys_lock<Ctx: Context>(y: Sys<Sh<Ctx>>, net: ISet<Msg<Sh<Ctx>>>, m: Machine<Ctx>) -> bool {
    forall|u: int, v: int| 0 <= u < m.gave@@.len() && 0 <= v < m.gave@@.len() ==>
        (#[trigger] m.gave@@[u] matches Output::Vote(a) ==> (#[trigger] m.gave@@[v] matches Output::Vote(b) ==>
            (a.typ == VoteType::Precommit && b.typ == VoteType::Prevote && rv(a.round) < rv(b.round) ==>
                (a.value matches NilOrVal::Val(x) ==> (b.value matches NilOrVal::Val(z) ==>
                    (x != z ==> polka_in::<Sh<Ctx>>(y, net, rv(a.round), rv(b.round), z)))))))
}

/// A lock, a valid value and a decision are never lost: the decision a driver holds after some call, it holds after every later
/// one. So it does the lock and the valid value, or one of a later round. A valid value may be given anew in its round, with the same id.
pub open spec fn never_loses<Ctx: Context>(m: Machine<Ctx>) -> bool {
    forall|x: int, z: int| 0 <= x <= z < m.run@.at.len() ==> ({
        let (a, b) = ((#[trigger] m.run@.at[x]).round_state, (#[trigger] m.run@.at[z]).round_state);
        &&& a.locked matches Some(l) ==> b.locked is Some && (b.locked == a.locked || rv(l.round) < rv(b.locked->Some_0.round))
        &&& a.valid matches Some(l) ==> b.valid is Some && (rv(l.round) < rv(b.valid->Some_0.round) || same_at::<Ctx>(l, b.valid->Some_0))
        &&& a.decision is Some ==> b.decision == a.decision
    })
}

/// A value of the same round and with the same id.
pub open spec fn same_at<Ctx: Context>(a: RoundValue<Ctx::Value>, b: RoundValue<Ctx::Value>) -> bool { a.round == b.round && a.value.spec_id() == b.value.spec_id() }

/// The driver has left nothing undone that the stored messages allow, if its host kept to the order (`in_order`).
pub open spec fn nothing_undone<Ctx: Context>(d: Driver<Ctx>) -> bool {
    d.orderly@ && d.proposer is Some
        ==> settled_but::<Ctx>(d.vote_keeper, d.proposal_keeper, d.round_state, ISet::empty(), None)
}

/// Whatever a host does, a call leaves undone only what was undone before it: of each rule that applies when it returns to a driver whose
/// round has a proposer. What it says of a step or a round that begins in the call is in `left_fixed` (published.rs).
pub open spec fn catches_up<Ctx: Context>(m: Machine<Ctx>) -> bool {
    forall|x: int| 0 <= x < m.run@.calls.len() && (#[trigger] m.run@.calls[x]) is Process && m.run@.at[x + 1].live() ==> ({
        let (a, b) = (m.run@.at[x], m.run@.at[x + 1]);
        settled_but::<Ctx>(b.vote_keeper, b.proposal_keeper, b.round_state, ISet::empty(), Some(a.past()))
    })
}

// ---------------------------------------------------------------
// One machine's run
// ---------------------------------------------------------------

proof fn lemma_keeps_trans<D: Dom>(a: Node<D>, b: Node<D>, c: Node<D>)
    requires keeps::<D>(a, b), keeps::<D>(b, c),
    ensures keeps::<D>(a, c),
{
}

/// What one call does to the driver's log.
proof fn lemma_did<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>)
    requires did::<Ctx>(a, k, b),
    ensures
        a.wf(), b.wf(), a.me().height == a.round_state.height,
        b.me() == a.me(), a.log@@.is_prefix_of(b.log@@), keeps::<Sh<Ctx>>(a.st(), b.st()),
        b.handed() == a.handed() + lower_all::<Ctx>(outputs_of::<Ctx>(k)),
        exactly::<Ctx>(a.round_state.height, outputs_of::<Ctx>(k), lower_all::<Ctx>(outputs_of::<Ctx>(k))),
        b.heard() == a.heard() + took::<Ctx>(a.me(), k),
{
    let h = a.round_state.height;
    lemma_exactly_none::<Ctx>(h);
    let none = Seq::<Output<Ctx>>::empty();
    assert(lower_all::<Ctx>(none) =~= Seq::empty());
    assert(a.handed() + lower_all::<Ctx>(none) =~= a.handed());
    assert(a.heard() + Seq::<Msg<Sh<Ctx>>>::empty() =~= a.heard());
    if let Call::Process(m, r) = k {
        if refusal::<Ctx>(a, m) is None {
            if let Ok(v) = r {
                let xs = choose|xs: Seq<Out<Sh<Ctx>>>| b.handed() == a.handed() + xs && #[trigger] exactly::<Ctx>(h, v@, xs);
                assert(outputs_of::<Ctx>(k) == v@);
            } else {
                assert(outputs_of::<Ctx>(k) == none);
            }
        } else {
            assert(outputs_of::<Ctx>(k) == none);
        }
    } else {
        assert(outputs_of::<Ctx>(k) == none);
    }
}

/// Where the machine stood before call `x`.
proof fn lemma_at<Ctx: Context>(m: Machine<Ctx>, x: int)
    requires m.ok(), 0 <= x < m.run@.at.len(),
    ensures
        m.run@.at[x].wf(), m.run@.at[x].me() == m.run@.at[0].me(),
        m.run@.at[x].handed() == lower_all::<Ctx>(outputs::<Ctx>(m.run@.calls.take(x))),
        exactly::<Ctx>(m.run@.at[0].me().height, outputs::<Ctx>(m.run@.calls.take(x)), m.run@.at[x].handed()),
        x == 0 ==> m.run@.at[x].heard().len() == 0,
        forall|p: Msg<Sh<Ctx>>| #[trigger] m.run@.at[x].heard().contains(p) <==> exists|c: int| 0 <= c < x && (#[trigger] took_at::<Ctx>(m, c)).contains(p),
    decreases x,
{
    hide(Driver::wf);
    hide(processed);
    let r = m.run@;
    let d = r.at[x];
    let h = r.at[0].me().height;
    if x == 0 {
        assert(r.calls.take(0) =~= Seq::empty());
        lemma_exactly_none::<Ctx>(h);
        assert(d.handed() =~= Seq::empty());
        assert(lower_all::<Ctx>(outputs::<Ctx>(r.calls.take(0))) =~= Seq::empty());
    } else {
        let a = r.at[x - 1];
        let k = r.calls[x - 1];
        lemma_at::<Ctx>(m, x - 1);
        assert(did::<Ctx>(r.at[x - 1], r.calls[x - 1], r.at[x - 1 + 1]));
        lemma_did::<Ctx>(a, k, d);
        let (os, ps) = (outputs::<Ctx>(r.calls.take(x - 1)), outputs_of::<Ctx>(k));
        assert(r.calls.take(x).drop_last() =~= r.calls.take(x - 1));
        assert(r.calls.take(x).last() == k);
        assert(outputs::<Ctx>(r.calls.take(x)) == os + ps);
        lemma_exactly_add::<Ctx>(h, os, lower_all::<Ctx>(os), ps, lower_all::<Ctx>(ps));
        let tk = took_at::<Ctx>(m, x - 1);
        assert forall|p: Msg<Sh<Ctx>>| #[trigger] d.heard().contains(p) <==> exists|c: int| 0 <= c < x && (#[trigger] took_at::<Ctx>(m, c)).contains(p) by {
            if d.heard().contains(p) {
                let q = choose|q: int| 0 <= q < d.heard().len() && d.heard()[q] == p;
                if q < a.heard().len() {
                    assert(a.heard()[q] == p);
                    assert(a.heard().contains(p));
                } else {
                    assert(tk[q - a.heard().len()] == p);
                    assert(took_at::<Ctx>(m, x - 1).contains(p));
                }
            }
            if exists|c: int| 0 <= c < x && (#[trigger] took_at::<Ctx>(m, c)).contains(p) {
                let c = choose|c: int| 0 <= c < x && (#[trigger] took_at::<Ctx>(m, c)).contains(p);
                if c < x - 1 {
                    assert(a.heard().contains(p));
                    let q = choose|q: int| 0 <= q < a.heard().len() && a.heard()[q] == p;
                    assert(d.heard()[q] == p);
                } else {
                    let q = choose|q: int| 0 <= q < tk.len() && tk[q] == p;
                    assert(d.heard()[a.heard().len() + q] == p);
                }
            }
        }
    }
}

proof fn lemma_kept<Ctx: Context>(m: Machine<Ctx>, x: int, z: int)
    requires m.ok(), 0 <= x <= z < m.run@.at.len(),
    ensures keeps::<Sh<Ctx>>(m.run@.at[x].st(), m.run@.at[z].st()),
    decreases z - x,
{
    let r = m.run@;
    if x < z {
        lemma_kept::<Ctx>(m, x, z - 1);
        assert(did::<Ctx>(r.at[z - 1], r.calls[z - 1], r.at[z - 1 + 1]));
        lemma_did::<Ctx>(r.at[z - 1], r.calls[z - 1], r.at[z]);
        lemma_keeps_trans::<Sh<Ctx>>(r.at[x].st(), r.at[z - 1].st(), r.at[z].st());
    }
}

proof fn lemma_did_more<Ctx: Context>(a: Driver<Ctx>, k: Call<Ctx>, b: Driver<Ctx>)
    requires did::<Ctx>(a, k, b),
    ensures more::<Sh<Ctx>>(a.st(), b.st()),
{
    if let Call::Process(m, _) = k {
        if refusal::<Ctx>(a, m) is None { assert(stays::<Ctx>(a, b)); }
    } else { assert(b.st() == a.st()); }
}

/// Whatever was received stays received.
proof fn lemma_more_kept<Ctx: Context>(m: Machine<Ctx>, x: int, z: int)
    requires m.ok(), 0 <= x <= z < m.run@.at.len(),
    ensures more::<Sh<Ctx>>(m.run@.at[x].st(), m.run@.at[z].st()),
    decreases z - x,
{
    hide(did);
    let r = m.run@;
    if x < z {
        lemma_more_kept::<Ctx>(m, x, z - 1);
        assert(did::<Ctx>(r.at[z - 1], r.calls[z - 1], r.at[z - 1 + 1]));
        lemma_did_more::<Ctx>(r.at[z - 1], r.calls[z - 1], r.at[z]);
    }
}

proof fn lemma_catches_up<Ctx: Context>(m: Machine<Ctx>)
    requires m.ok(), no_split::<Sh<Ctx>>(m.driver.me(), m.driver.st()),
    ensures catches_up::<Ctx>(m),
{
    let r = m.run@;
    assert forall|x: int| 0 <= x < r.calls.len() && (#[trigger] r.calls[x]) is Process && r.at[x + 1].live() implies ({
        let (a, b) = (r.at[x], r.at[x + 1]);
        settled_but::<Ctx>(b.vote_keeper, b.proposal_keeper, b.round_state, ISet::empty(), Some(a.past()))
    }) by {
        let (a, b) = (r.at[x], r.at[x + 1]);
        assert(did::<Ctx>(a, r.calls[x], b));
        lemma_at::<Ctx>(m, x + 1);
        lemma_at::<Ctx>(m, r.at.len() - 1);
        lemma_more_kept::<Ctx>(m, x + 1, r.at.len() - 1);
        lemma_fair_less::<Sh<Ctx>>(b.me(), b.st(), m.driver.st());
        if refusal::<Ctx>(a, r.calls[x]->Process_0) is Some { lemma_as_before::<Ctx>(a.past()); }
        else { assert(leaves::<Ctx>(a, b)); }
    }
}

/// The process has received two thirds of the prevotes of a round for its valid value.
spec fn valid_backed<D: Dom>(c: Me<D>, s: Node<D>) -> bool {
    s.valid matches Some(l) ==> has_quorum::<D>(c.vals, s.votes, Kind::Prevote, c.height, l.round, Some(D::id(l.value)))
}

/// Every rule keeps this.
proof fn lemma_backed_next<D: Dom>(c: Me<D>, s: Node<D>, s1: Node<D>)
    requires valid_backed::<D>(c, s), Tm::<D>::next(s, s1, Who::Correct(c)),
    ensures valid_backed::<D>(c, s1),
{
    if s1.valid is Some && s1.valid == s.valid {
        let l = s1.valid->Some_0;
        lemma_quorum_grows::<D>(c.vals, s.votes, s1.votes, Kind::Prevote, c.height, l.round, Some(D::id(l.value)));
    }
}

proof fn lemma_backed_trace<D: Dom>(c: Me<D>, b: Seq<Node<D>>, k: int)
    requires gl::is_behavior::<Tm<D>>(b, Who::Correct(c)), 0 <= k < b.len(),
    ensures valid_backed::<D>(c, b[k]),
    decreases k,
{
    if k > 0 {
        lemma_backed_trace::<D>(c, b, k - 1);
        assert(Tm::<D>::next(b[k - 1], b[k - 1 + 1], Who::Correct(c)));
        lemma_backed_next::<D>(c, b[k - 1], b[k]);
    }
}

/// So it is of any driver: its log is a behavior of the model.
proof fn lemma_backed<Ctx: Context>(d: Driver<Ctx>)
    requires d.wf(),
    ensures valid_backed::<Sh<Ctx>>(d.me(), d.st()),
{
    hide(Driver::wf);
    lemma_wf_log::<Ctx>(d);
    reveal(certified);
    let (s, l) = (init_node::<Sh<Ctx>>(), d.log@@);
    gl::theorem_log_refines_from::<Tm<Sh<Ctx>>>(s, l, Who::Correct(d.me()));
    let b = gl::trace_of_from::<Tm<Sh<Ctx>>>(s, l);
    lemma_backed_trace::<Sh<Ctx>>(d.me(), b, b.len() - 1);
    gl::lemma_boundaries_basic::<Tm<Sh<Ctx>>>(l);
    gl::lemma_replay_over_marks_from::<Tm<Sh<Ctx>>>(s, l, gl::boundaries::<Tm<Sh<Ctx>>>(l).last(), l.len() as int);
    assert(l.take(l.len() as int) =~= l);
}

/// Two valid values of one round have one id: each has two thirds of the round's prevotes among the votes received by the end.
proof fn lemma_one_valid<Ctx: Context>(m: Machine<Ctx>, x: int, z: int)
    requires
        m.ok(), no_split::<Sh<Ctx>>(m.driver.me(), m.driver.st()), 0 <= x <= z < m.run@.at.len(),
        m.run@.at[x].st().valid is Some, m.run@.at[z].st().valid is Some, m.run@.at[x].st().valid->Some_0.round == m.run@.at[z].st().valid->Some_0.round,
    ensures m.run@.at[x].st().valid->Some_0.value.spec_id() == m.run@.at[z].st().valid->Some_0.value.spec_id(),
{
    hide(Driver::wf);
    let last = m.run@.at.len() - 1;
    let (a, b, c, s) = (m.run@.at[x], m.run@.at[z], m.driver.me(), m.driver.st());
    lemma_at::<Ctx>(m, x);
    lemma_at::<Ctx>(m, z);
    lemma_at::<Ctx>(m, last);
    lemma_backed::<Ctx>(a);
    lemma_backed::<Ctx>(b);
    lemma_more_kept::<Ctx>(m, x, last);
    lemma_more_kept::<Ctx>(m, z, last);
    let (v, w) = (a.st().valid->Some_0, b.st().valid->Some_0);
    lemma_quorum_grows::<Sh<Ctx>>(c.vals, a.st().votes, s.votes, Kind::Prevote, c.height, v.round, Some(v.value.spec_id()));
    lemma_quorum_grows::<Sh<Ctx>>(c.vals, b.st().votes, s.votes, Kind::Prevote, c.height, w.round, Some(w.value.spec_id()));
}

proof fn lemma_never_loses<Ctx: Context>(m: Machine<Ctx>)
    requires m.ok(), no_split::<Sh<Ctx>>(m.driver.me(), m.driver.st()),
    ensures never_loses::<Ctx>(m),
{
    hide(Driver::wf);
    let r = m.run@;
    assert forall|x: int, z: int| 0 <= x <= z < r.at.len() implies ({
        let (a, b) = ((#[trigger] r.at[x]).round_state, (#[trigger] r.at[z]).round_state);
        &&& a.locked matches Some(l) ==> b.locked is Some && (b.locked == a.locked || rv(l.round) < rv(b.locked->Some_0.round))
        &&& a.valid matches Some(l) ==> b.valid is Some && (rv(l.round) < rv(b.valid->Some_0.round) || same_at::<Ctx>(l, b.valid->Some_0))
        &&& a.decision is Some ==> b.decision == a.decision
    }) by {
        lemma_at::<Ctx>(m, x);
        lemma_at::<Ctx>(m, z);
        lemma_kept::<Ctx>(m, x, z);
        let (a, b) = (r.at[x].round_state, r.at[z].round_state);
        lemma_wf_log::<Ctx>(r.at[x]);
        lemma_wf_log::<Ctx>(r.at[z]);
        if a.locked is Some && b.locked is Some { lemma_rv(a.locked->Some_0.round, b.locked->Some_0.round); }
        if a.valid is Some && b.valid is Some && rv(a.valid->Some_0.round) == rv(b.valid->Some_0.round) {
            lemma_one_valid::<Ctx>(m, x, z);
            lemma_rv(a.valid->Some_0.round, b.valid->Some_0.round);
        }
        if a.decision is Some { lemma_rv(a.decision->Some_0.round, b.decision->Some_0.round); }
    }
}

// ---------------------------------------------------------------
// Broadcasts on the wire
// ---------------------------------------------------------------

/// What a process hands out, as the wire carries it: every message once for each of `n` nodes.
spec fn carried<D: Dom>(n: int, xs: Seq<Out<D>>) -> Seq<Wire<D>>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else {
        let r = carried::<D>(n, xs.drop_last());
        match xs.last() { Out::Net(m) => r + Seq::new(n as nat, |i: int| Wire { to: i, msg: m }), _ => r }
    }
}

proof fn lemma_carried_add<D: Dom>(n: int, a: Seq<Out<D>>, b: Seq<Out<D>>)
    ensures carried::<D>(n, a + b) == carried::<D>(n, a) + carried::<D>(n, b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(carried::<D>(n, a) + carried::<D>(n, b) =~= carried::<D>(n, a));
    } else {
        lemma_carried_add::<D>(n, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        assert(carried::<D>(n, a + b) =~= carried::<D>(n, a) + carried::<D>(n, b));
    }
}

proof fn lemma_carried_has<D: Dom>(n: int, xs: Seq<Out<D>>, q: int, to: int, m: Msg<D>) -> (u: int)
    requires 0 <= q < xs.len(), xs[q] == Out::Net(m), 0 <= to < n,
    ensures 0 <= u < carried::<D>(n, xs).len(), carried::<D>(n, xs)[u] == (Wire { to, msg: m }),
    decreases xs.len(),
{
    let r = carried::<D>(n, xs.drop_last());
    if q == xs.len() - 1 { r.len() + to } else { lemma_carried_has::<D>(n, xs.drop_last(), q, to, m) }
}

proof fn lemma_carried_from<D: Dom>(n: int, xs: Seq<Out<D>>, u: int)
    requires 0 <= u < carried::<D>(n, xs).len(),
    ensures xs.contains(Out::Net(carried::<D>(n, xs)[u].msg)),
    decreases xs.len(),
{
    let r = carried::<D>(n, xs.drop_last());
    if u < r.len() {
        lemma_carried_from::<D>(n, xs.drop_last(), u);
        let o = Out::<D>::Net(carried::<D>(n, xs)[u].msg);
        let q = choose|q: int| 0 <= q < xs.drop_last().len() && xs.drop_last()[q] == o;
        assert(xs[q] == o);
    } else {
        assert(xs[xs.len() - 1] == Out::<D>::Net(carried::<D>(n, xs)[u].msg));
    }
}

/// The log records as sent exactly the messages among what it hands out.
proof fn lemma_said_outs<D: Dom>(l: Log<D>, p: Msg<D>)
    ensures said::<D>(l, p) <==> outs::<D>(l).contains(Out::Net(p)),
{
    let f = sent_of::<D>();
    if said::<D>(l, p) {
        let q = choose|q: int| 0 <= q < l.len() && f(#[trigger] l[q]) == Some(Out::Net(p));
        gx::lemma_picks_has::<Tm<D>, Out<D>>(l, f, q);
    }
    if outs::<D>(l).contains(Out::Net(p)) {
        let u = choose|u: int| 0 <= u < outs::<D>(l).len() && outs::<D>(l)[u] == Out::<D>::Net(p);
        gx::lemma_picks_from::<Tm<D>, Out<D>>(l, f, u);
    }
}

// ---------------------------------------------------------------
// The runs, as the run model has them
// ---------------------------------------------------------------

spec fn for_me<D: Dom>(i: int, ps: Seq<Msg<D>>) -> Seq<Wire<D>> { ps.map_values(|p: Msg<D>| Wire { to: i, msg: p }) }

spec fn run_of<Ctx: Context>(n: int, i: int, m: Machine<Ctx>, ts: Seq<int>, te: Seq<int>) -> NodeRun<Tm<Sh<Ctx>>, Wire<Sh<Ctx>>> {
    let at = m.run@.at;
    NodeRun {
        logs: Seq::new(at.len(), |x: int| at[x].log@@),
        sent: Seq::new(at.len(), |x: int| carried::<Sh<Ctx>>(n, at[x].handed())),
        recvd: Seq::new(at.len(), |x: int| for_me::<Sh<Ctx>>(i, at[x].heard())),
        ts, te,
    }
}

proof fn lemma_grows_add<T>(a: Seq<T>, b: Seq<T>)
    ensures grows(a, a + b),
{
    gx::lemma_grows_concat(a, b);
}

/// A machine's calls keep the run model's contract.
proof fn lemma_run_of<Ctx: Context>(y: Sys<Sh<Ctx>>, i: int, m: Machine<Ctx>, ts: Seq<int>, te: Seq<int>)
    requires 0 <= i < y.procs.len(), plays::<Ctx>(y, i, m), ts.len() == m.run@.calls.len(), te.len() == ts.len(),
    ensures
        gx::node_ok::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, i, run_of::<Ctx>(y.procs.len() as int + 1, i, m, ts, te)),
        gx::final_log(run_of::<Ctx>(y.procs.len() as int + 1, i, m, ts, te)) == m.driver.log@@,
{
    let n = y.procs.len() as int + 1;
    let r = run_of::<Ctx>(n, i, m, ts, te);
    let at = m.run@.at;
    lemma_at::<Ctx>(m, 0);
    assert(r.recvd[0].len() == 0);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] gx::call_ok(r, c) by {
        let (a, k, b) = (at[c], m.run@.calls[c], at[c + 1]);
        assert(did::<Ctx>(at[c], m.run@.calls[c], at[c + 1]));
        lemma_did::<Ctx>(a, k, b);
        assert(b.log@@.take(a.log@@.len() as int) =~= a.log@@);
        lemma_carried_add::<Sh<Ctx>>(n, a.handed(), lower_all::<Ctx>(outputs_of::<Ctx>(k)));
        lemma_grows_add(r.sent[c], carried::<Sh<Ctx>>(n, lower_all::<Ctx>(outputs_of::<Ctx>(k))));
        assert(for_me::<Sh<Ctx>>(i, a.heard() + took::<Ctx>(a.me(), k)) =~= r.recvd[c] + for_me::<Sh<Ctx>>(i, took::<Ctx>(a.me(), k)));
        lemma_grows_add(r.recvd[c], for_me::<Sh<Ctx>>(i, took::<Ctx>(a.me(), k)));
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, i, r, c) by {
        let d = at[c];
        let l = d.log@@;
        assert forall|u: int| 0 <= u < r.sent[c].len() implies TmWire.recorded(y, i, l, #[trigger] r.sent[c][u]) by {
            lemma_carried_from::<Sh<Ctx>>(n, d.handed(), u);
            lemma_said_outs::<Sh<Ctx>>(l, r.sent[c][u].msg);
        }
        assert forall|q: int| 0 <= q < l.len() && TmWire.is_rcv(#[trigger] l[q]) implies
            exists|z: int| 0 <= z < r.recvd[c].len() && TmWire.reads(y, i, l[q], #[trigger] r.recvd[c][z]) by {
            gx::lemma_picks_has::<Tm<Sh<Ctx>>, Msg<Sh<Ctx>>>(l, recv_of::<Sh<Ctx>>(), q);
            let z = choose|z: int| 0 <= z < d.heard().len() && #[trigger] d.heard()[z] == recv_of::<Sh<Ctx>>()(l[q])->Some_0;
            assert(TmWire.reads(y, i, l[q], r.recvd[c][z]));
        }
    }
}

/// The faulty validators: one call, before all others, that says everything they ever say.
spec fn faulty_run<D: Dom>(n: int, l: Log<D>, now: int) -> NodeRun<Tm<D>, Wire<D>> {
    NodeRun {
        logs: seq![Seq::empty(), l],
        sent: seq![Seq::empty(), carried::<D>(n, outs::<D>(l))],
        recvd: seq![Seq::empty(), Seq::empty()],
        ts: seq![now], te: seq![now],
    }
}

proof fn lemma_faulty_run<D: Dom>(y: Sys<D>, i: int, l: Log<D>, now: int)
    requires ins::<D>(l).len() == 0,
    ensures
        gx::node_ok::<Tm<D>, TmWire>(TmWire, y, i, faulty_run::<D>(y.procs.len() as int + 1, l, now)),
        gx::timing_ok(faulty_run::<D>(y.procs.len() as int + 1, l, now)), gx::final_log(faulty_run::<D>(y.procs.len() as int + 1, l, now)) == l,
{
    let n = y.procs.len() as int + 1;
    let r = faulty_run::<D>(n, l, now);
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] gx::call_ok(r, c) by {
        assert(l.take(0) =~= Seq::empty());
        assert(r.sent[1].take(0) =~= Seq::empty());
        assert(r.recvd[1].take(0) =~= Seq::empty());
    }
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<Tm<D>, TmWire>(TmWire, y, i, r, c) by {
        assert forall|u: int| 0 <= u < r.sent[c].len() implies TmWire.recorded(y, i, r.logs[c], #[trigger] r.sent[c][u]) by {
            lemma_carried_from::<D>(n, outs::<D>(l), u);
            lemma_said_outs::<D>(l, r.sent[c][u].msg);
        }
        assert forall|q: int| 0 <= q < r.logs[c].len() && ExecBridge::<Tm<D>>::is_rcv(&TmWire, #[trigger] r.logs[c][q]) implies
            exists|z: int| 0 <= z < r.recvd[c].len() && TmWire.reads(y, i, r.logs[c][q], #[trigger] r.recvd[c][z]) by {
            gx::lemma_picks_has::<Tm<D>, Msg<D>>(l, recv_of::<D>(), q);
        }
    }
}

/// A moment before all the calls.
proof fn before_all(ts: Seq<Seq<int>>) -> (now: int)
    ensures forall|i: int, x: int| 0 <= i < ts.len() && 0 <= x < ts[i].len() ==> now < #[trigger] ts[i][x],
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else {
        let a = before_all(ts.drop_last());
        let b = before(ts.last());
        let now = if a < b { a } else { b };
        assert forall|i: int, x: int| 0 <= i < ts.len() && 0 <= x < ts[i].len() implies now < #[trigger] ts[i][x] by {
            if i < ts.len() - 1 { assert(ts.drop_last()[i][x] == ts[i][x]); } else { assert(ts.last()[x] == ts[i][x]); }
        }
        now
    }
}

proof fn before(ts: Seq<int>) -> (now: int)
    ensures forall|x: int| 0 <= x < ts.len() ==> now < #[trigger] ts[x],
    decreases ts.len(),
{
    if ts.len() == 0 { 0 } else {
        let a = before(ts.drop_last());
        let now = if a < ts.last() { a } else { ts.last() - 1 };
        assert forall|x: int| 0 <= x < ts.len() implies now < #[trigger] ts[x] by { if x < ts.len() - 1 { assert(ts.drop_last()[x] == ts[x]); } }
        now
    }
}

/// The messages of `ps` in a faulty validator's name.
proof fn faulty_ones<D: Dom>(f: spec_fn(D::Addr) -> bool, ps: Seq<Msg<D>>) -> (r: Seq<Msg<D>>)
    ensures forall|p: Msg<D>| #[trigger] r.contains(p) <==> ps.contains(p) && f(p.from()),
    decreases ps.len(),
{
    if ps.len() == 0 { Seq::empty() } else {
        let d = faulty_ones::<D>(f, ps.drop_last());
        let p = ps.last();
        let r = if f(p.from()) { d.push(p) } else { d };
        assert forall|q: Msg<D>| #[trigger] r.contains(q) <==> ps.contains(q) && f(q.from()) by {
            if r.contains(q) {
                let z = choose|z: int| 0 <= z < r.len() && r[z] == q;
                if z < d.len() {
                    assert(d.contains(d[z]));
                    let w = choose|w: int| 0 <= w < ps.drop_last().len() && ps.drop_last()[w] == q;
                    assert(ps[w] == q);
                } else { assert(ps[ps.len() - 1] == q); }
            }
            if ps.contains(q) && f(q.from()) {
                let w = choose|w: int| 0 <= w < ps.len() && ps[w] == q;
                if w < ps.len() - 1 {
                    assert(ps.drop_last()[w] == q);
                    assert(d.contains(q));
                    let z = choose|z: int| 0 <= z < d.len() && d[z] == q;
                    assert(r[z] == q);
                } else { assert(r[r.len() - 1] == q); }
            }
        }
        r
    }
}

/// Everything the machines took in under a faulty validator's name.
proof fn faulty_said<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>) -> (r: Seq<Msg<Sh<Ctx>>>)
    ensures forall|p: Msg<Sh<Ctx>>| #[trigger] r.contains(p) <==> faulty::<Sh<Ctx>>(y)(p.from()) && exists|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).driver.heard().contains(p),
    decreases ms.len(),
{
    let f = faulty::<Sh<Ctx>>(y);
    if ms.len() == 0 { Seq::empty() } else {
        let d = faulty_said::<Ctx>(y, ms.drop_last());
        let e = faulty_ones::<Sh<Ctx>>(f, ms.last().driver.heard());
        let r = d + e;
        assert forall|p: Msg<Sh<Ctx>>| #[trigger] r.contains(p) <==> f(p.from()) && exists|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).driver.heard().contains(p) by {
            if r.contains(p) {
                let z = choose|z: int| 0 <= z < r.len() && r[z] == p;
                if z < d.len() {
                    assert(d.contains(d[z]));
                    let i = choose|i: int| 0 <= i < ms.drop_last().len() && (#[trigger] ms.drop_last()[i]).driver.heard().contains(p);
                    assert(ms[i].driver.heard().contains(p));
                } else {
                    assert(e.contains(e[z - d.len()]));
                    assert(ms[ms.len() - 1].driver.heard().contains(p));
                }
            }
            if f(p.from()) && exists|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).driver.heard().contains(p) {
                let i = choose|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).driver.heard().contains(p);
                if i < ms.len() - 1 {
                    assert(ms.drop_last()[i].driver.heard().contains(p));
                    assert(d.contains(p));
                    let z = choose|z: int| 0 <= z < d.len() && d[z] == p;
                    assert(r[z] == p);
                } else {
                    assert(e.contains(p));
                    let z = choose|z: int| 0 <= z < e.len() && e[z] == p;
                    assert(r[d.len() + z] == p);
                }
            }
        }
        r
    }
}

// ---------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------

/// Under the fault bound, no process has received quorums for two different things in one round.
proof fn lemma_no_split<D: Dom>(y: Sys<D>, ds: DState<D>, i: int)
    requires sys_ok::<D>(y), inv::<D>(y, ds), 0 <= i < y.procs.len(),
    ensures no_split::<D>(me_of::<D>(y, i), ds.nodes[i]),
{
    let c = me_of::<D>(y, i);
    let s = ds.nodes[i];
    assert(node_inv::<D>(y, ds.net, y.procs[i], ds.nodes[i]));
    assert forall|k: Kind, r: int, a: Option<D::Id>, b: Option<D::Id>|
        #[trigger] has_quorum::<D>(c.vals, s.votes, k, c.height, r, a) && #[trigger] has_quorum::<D>(c.vals, s.votes, k, c.height, r, b) implies a == b by {
        let x = lemma_quorums_meet(y.vals, voters::<D>(s.votes, k, c.height, r, a), voters::<D>(s.votes, k, c.height, r, b), faulty::<D>(y));
        let who = y.vals[x].0;
        let j = choose|j: int| 0 <= j < y.procs.len() && y.procs[j] == who;
        assert(node_inv::<D>(y, ds.net, y.procs[j], ds.nodes[j]));
        let (v, w) = (mkvote::<D>(k, c.height, r, a, who), mkvote::<D>(k, c.height, r, b, who));
        assert(sent_by::<D>(ds.net, who, v) && sent_by::<D>(ds.net, who, w));
    }
}

/// What a machine handed out, its driver's log says, one for one.
proof fn lemma_gave<Ctx: Context>(m: Machine<Ctx>)
    requires m.ok(),
    ensures
        m.driver.wf(), m.driver.handed() == lower_all::<Ctx>(m.gave@@), m.gave@@ == raise_all::<Ctx>(m.driver.me().height, m.driver.handed()),
        forall|p: Msg<Sh<Ctx>>| #[trigger] said::<Sh<Ctx>>(m.driver.log@@, p) <==> gave_out::<Ctx>(m, p),
        forall|p: Msg<Sh<Ctx>>| #[trigger] m.driver.heard().contains(p) <==> took_in::<Ctx>(m, p),
{
    let r = m.run@;
    let e = r.at.len() - 1;
    let d = m.driver;
    lemma_at::<Ctx>(m, e);
    assert(r.calls.take(e) =~= r.calls);
    assert forall|p: Msg<Sh<Ctx>>| #[trigger] said::<Sh<Ctx>>(d.log@@, p) <==> gave_out::<Ctx>(m, p) by {
        lemma_said_outs::<Sh<Ctx>>(d.log@@, p);
        let o = Out::<Sh<Ctx>>::Net(p);
        if d.handed().contains(o) {
            let u = choose|u: int| 0 <= u < d.handed().len() && d.handed()[u] == o;
            assert(lower::<Ctx>(m.gave@@[u]) == o);
        }
        if gave_out::<Ctx>(m, p) {
            let u = choose|u: int| 0 <= u < m.gave@@.len() && lower::<Ctx>(#[trigger] m.gave@@[u]) == o;
            assert(d.handed()[u] == o);
        }
    }
}

/// The call that handed `p` out put it on the wire, for every node.
proof fn lemma_gives<Ctx: Context>(n: int, j: int, m: Machine<Ctx>, ts: Seq<int>, te: Seq<int>, c: int, p: Msg<Sh<Ctx>>, to: int) -> (u: int)
    requires m.ok(), ts.len() == m.run@.calls.len(), 0 <= c < m.run@.calls.len(), gives::<Ctx>(m.run@.calls[c], p), 0 <= to < n,
    ensures
        gx::handed_out(run_of::<Ctx>(n, j, m, ts, te), c, u),
        run_of::<Ctx>(n, j, m, ts, te).sent[c + 1][u] == (Wire::<Sh<Ctx>> { to, msg: p }),
{
    hide(Driver::wf);
    hide(processed);
    let (a, k, b) = (m.run@.at[c], m.run@.calls[c], m.run@.at[c + 1]);
    assert(did::<Ctx>(m.run@.at[c], m.run@.calls[c], m.run@.at[c + 1]));
    lemma_did::<Ctx>(a, k, b);
    let xs = lower_all::<Ctx>(outputs_of::<Ctx>(k));
    let q = choose|q: int| 0 <= q < outputs_of::<Ctx>(k).len() && lower::<Ctx>(#[trigger] outputs_of::<Ctx>(k)[q]) == Out::<Sh<Ctx>>::Net(p);
    assert(xs[q] == Out::<Sh<Ctx>>::Net(p));
    lemma_carried_add::<Sh<Ctx>>(n, a.handed(), xs);
    let v = lemma_carried_has::<Sh<Ctx>>(n, xs, q, to, p);
    carried::<Sh<Ctx>>(n, a.handed()).len() + v
}

/// A sound driver's log is certified, and ends in its state.
proof fn lemma_wf_log<Ctx: Context>(d: Driver<Ctx>)
    requires d.wf(),
    ensures certified::<Sh<Ctx>>(d.log@@, Who::Correct(d.me())), d.st() == replay_from::<Tm<Sh<Ctx>>>(init_node::<Sh<Ctx>>(), d.log@@), d.state() == d.st(),
{
    lemma_state::<Ctx>(d);
}

/// The machines' runs and the faulty validators', side by side.
spec fn all_runs<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, l: Log<Sh<Ctx>>, now: int) -> Seq<NodeRun<Tm<Sh<Ctx>>, Wire<Sh<Ctx>>>> {
    let n = y.procs.len() as int + 1;
    Seq::new(n as nat, |i: int| if i < ms.len() { run_of::<Ctx>(n, i, ms[i], ts[i], te[i]) } else { faulty_run::<Sh<Ctx>>(n, l, now) })
}

spec fn premises<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    &&& sys_ok::<Sh<Ctx>>(y) && ms.len() == y.procs.len()
    &&& forall|i: int| 0 <= i < ms.len() ==> plays::<Ctx>(y, i, #[trigger] ms[i])
    &&& one_at_a_time::<Ctx>(ms, ts, te) && delivered::<Ctx>(y, ms, ts, te)
}

/// The network's premise, as the run model has it.
proof fn lemma_net_ok<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, l: Log<Sh<Ctx>>, now: int)
    requires
        premises::<Ctx>(y, ms, ts, te),
        forall|i: int, x: int| 0 <= i < ts.len() && 0 <= x < ts[i].len() ==> now < #[trigger] ts[i][x],
        forall|p: Msg<Sh<Ctx>>| faulty::<Sh<Ctx>>(y)(p.from()) && (exists|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).driver.heard().contains(p)) ==> #[trigger] outs::<Sh<Ctx>>(l).contains(Out::Net(p)),
    ensures gx::net_ok::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, all_runs::<Ctx>(y, ms, ts, te, l, now)),
{
    hide(Driver::wf);
    hide(processed);
    let runs = all_runs::<Ctx>(y, ms, ts, te, l, now);
    let n = y.procs.len() as int + 1;
    assert forall|i: int, c: int, z: int| 0 <= i < runs.len() && #[trigger] gx::handed_in(runs[i], c, z) implies
        ExecBridge::<Tm<Sh<Ctx>>>::dst(&TmWire, y, runs[i].recvd[c + 1][z]) == i
        && exists|j: int, c2: int, u: int| 0 <= j < runs.len() && #[trigger] gx::handed_out(runs[j], c2, u)
            && runs[j].sent[c2 + 1][u] == runs[i].recvd[c + 1][z]
            && runs[j].te[c2] < runs[i].ts[c] by {
        if i < ms.len() {
            let m = ms[i];
            assert(plays::<Ctx>(y, i, ms[i]));
            assert(ts[i].len() == m.run@.calls.len());
            let (a, k, b) = (m.run@.at[c], m.run@.calls[c], m.run@.at[c + 1]);
            assert(did::<Ctx>(m.run@.at[c], m.run@.calls[c], m.run@.at[c + 1]));
            lemma_did::<Ctx>(a, k, b);
            lemma_at::<Ctx>(m, c);
            let q = z - a.heard().len();
            let p = took_at::<Ctx>(m, c)[q];
            assert(b.heard()[z] == p);
            let w = Wire::<Sh<Ctx>> { to: i, msg: p };
            assert(runs[i].recvd[c + 1][z] == w);
            if faulty::<Sh<Ctx>>(y)(p.from()) {
                lemma_gave::<Ctx>(m);
                assert(took_at::<Ctx>(m, c).contains(p));
                assert(took_in::<Ctx>(m, p));
                assert(ms[i].driver.heard().contains(p));
                let xs = outs::<Sh<Ctx>>(l);
                assert(xs.contains(Out::Net(p)));
                let o = choose|o: int| 0 <= o < xs.len() && xs[o] == Out::<Sh<Ctx>>::Net(p);
                let u = lemma_carried_has::<Sh<Ctx>>(n, xs, o, i, p);
                let j = ms.len() as int;
                assert(gx::handed_out(runs[j], 0, u));
                assert(now < ts[i][c]);
            } else {
                assert(sent_before::<Ctx>(ms, te, took_at::<Ctx>(m, c)[q], ts[i][c]));
                let (j, c2) = choose|j: int, c2: int| 0 <= j < ms.len() && 0 <= c2 < ms[j].run@.calls.len() && #[trigger] gives::<Ctx>(ms[j].run@.calls[c2], p) && te[j][c2] < ts[i][c];
                assert(plays::<Ctx>(y, j, ms[j]));
                assert(ts[j].len() == ms[j].run@.calls.len());
                let u = lemma_gives::<Ctx>(n, j, ms[j], ts[j], te[j], c2, p, i);
                assert(gx::handed_out(runs[j], c2, u));
            }
        }
    }
}

/// The logs of the machines, and the faulty validators', are the run model's.
/// Every node's log is certified.
proof fn lemma_certs<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, l: Log<Sh<Ctx>>, logs: Seq<Log<Sh<Ctx>>>)
    requires
        sys_ok::<Sh<Ctx>>(y), ms.len() == y.procs.len(), forall|i: int| 0 <= i < ms.len() ==> plays::<Ctx>(y, i, #[trigger] ms[i]), logs.len() == ms.len() + 1,
        forall|i: int| 0 <= i < ms.len() ==> (#[trigger] logs[i]) == ms[i].driver.log@@, logs[ms.len() as int] == l,
        certified::<Sh<Ctx>>(l, Who::Faulty(faulty::<Sh<Ctx>>(y))),
    ensures gc::certs_ok::<Tm<Sh<Ctx>>>(y, logs),
{
    hide(Driver::wf);
    hide(processed);
    hide(Machine::ok);
    assert(logs.len() == Tm::<Sh<Ctx>>::n(y));
    assert(Tm::<Sh<Ctx>>::cfg_ok(y));
    assert forall|i: int| 0 <= i < logs.len() implies gc::node_cert_from::<Tm<Sh<Ctx>>>(Tm::<Sh<Ctx>>::init_of(y, i), #[trigger] logs[i], Tm::<Sh<Ctx>>::consts(y, i)) by {
        reveal(certified);
        if i < ms.len() {
            assert(plays::<Ctx>(y, i, ms[i]));
            lemma_gave::<Ctx>(ms[i]);
            lemma_wf_log::<Ctx>(ms[i].driver);
        }
    }
}

/// The calls of one machine come one after the other.
proof fn lemma_timing<Ctx: Context>(ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, n: int, i: int)
    requires one_at_a_time::<Ctx>(ms, ts, te), 0 <= i < ms.len(),
    ensures ts[i].len() == ms[i].run@.calls.len(), te[i].len() == ts[i].len(), gx::timing_ok(run_of::<Ctx>(n, i, ms[i], ts[i], te[i])),
{
    let r = run_of::<Ctx>(n, i, ms[i], ts[i], te[i]);
    assert(ts[i].len() == ms[i].run@.calls.len() && te[i].len() == ms[i].run@.calls.len());
    assert forall|c: int| 0 <= c < gx::ncalls(r) implies #[trigger] r.ts[c] <= r.te[c] && (c + 1 < gx::ncalls(r) ==> r.te[c] <= r.ts[c + 1]) by {
        assert(ts[i][c] <= te[i][c]);
        if c + 1 < ts[i].len() { assert(te[i][c] <= ts[i][c + 1]); }
    }
}

/// One node's run, as the library asks for it.
proof fn lemma_one_run<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, l: Log<Sh<Ctx>>, now: int, i: int)
    requires premises::<Ctx>(y, ms, ts, te), ins::<Sh<Ctx>>(l).len() == 0, 0 <= i <= ms.len(),
    ensures ({
        let r = all_runs::<Ctx>(y, ms, ts, te, l, now)[i];
        &&& gx::node_ok::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, i, r) && gx::timing_ok(r)
        &&& gx::final_log(r) == (if i < ms.len() { ms[i].driver.log@@ } else { l })
    }),
{
    hide(gx::node_ok);
    hide(gx::timing_ok);
    if i < ms.len() {
        assert(plays::<Ctx>(y, i, ms[i]));
        lemma_timing::<Ctx>(ms, ts, te, y.procs.len() as int + 1, i);
        lemma_run_of::<Ctx>(y, i, ms[i], ts[i], te[i]);
    } else {
        lemma_faulty_run::<Sh<Ctx>>(y, i, l, now);
    }
}

proof fn lemma_exec_ok<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, l: Log<Sh<Ctx>>, now: int)
    requires
        premises::<Ctx>(y, ms, ts, te),
        ins::<Sh<Ctx>>(l).len() == 0, certified::<Sh<Ctx>>(l, Who::Faulty(faulty::<Sh<Ctx>>(y))),
        gx::net_ok::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, all_runs::<Ctx>(y, ms, ts, te, l, now)),
    ensures
        gx::exec_ok::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, all_runs::<Ctx>(y, ms, ts, te, l, now)),
        gc::certs_ok::<Tm<Sh<Ctx>>>(y, gx::finals(all_runs::<Ctx>(y, ms, ts, te, l, now))),
        forall|i: int| 0 <= i < ms.len() ==> (#[trigger] gx::finals(all_runs::<Ctx>(y, ms, ts, te, l, now))[i]) == ms[i].driver.log@@,
        gx::finals(all_runs::<Ctx>(y, ms, ts, te, l, now))[ms.len() as int] == l,
{
    hide(Driver::wf);
    hide(processed);
    hide(Machine::ok);
    hide(gx::node_ok);
    hide(gx::timing_ok);
    hide(gx::final_log);
    hide(gx::net_ok);
    let runs = all_runs::<Ctx>(y, ms, ts, te, l, now);
    let logs = gx::finals(runs);
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, i, #[trigger] runs[i]) && gx::timing_ok(runs[i])
        && gx::final_log(runs[i]) == (if i < ms.len() { ms[i].driver.log@@ } else { l }) by { lemma_one_run::<Ctx>(y, ms, ts, te, l, now, i); }
    assert forall|i: int| 0 <= i < runs.len() implies (#[trigger] logs[i]) == (if i < ms.len() { ms[i].driver.log@@ } else { l }) by { assert(logs[i] == gx::final_log(runs[i])); }
    lemma_certs::<Ctx>(y, ms, l, logs);
}

/// What the logs record as sent is `network`.
proof fn lemma_ends_with<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, logs: Seq<Log<Sh<Ctx>>>, ps: Seq<Msg<Sh<Ctx>>>, end: ISet<Msg<Sh<Ctx>>>)
    requires
        ms.len() == y.procs.len(), forall|i: int| 0 <= i < ms.len() ==> plays::<Ctx>(y, i, #[trigger] ms[i]),
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] logs[i] == ms[i].driver.log@@,
        forall|p: Msg<Sh<Ctx>>| #[trigger] outs::<Sh<Ctx>>(logs[ms.len() as int]).contains(Out::Net(p)) <==> ps.contains(p),
        forall|p: Msg<Sh<Ctx>>| #[trigger] ps.contains(p) <==> faulty::<Sh<Ctx>>(y)(p.from()) && exists|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).driver.heard().contains(p),
        forall|p: Msg<Sh<Ctx>>| #[trigger] end.contains(p) <==> exists|i: int| 0 <= i <= y.procs.len() && said::<Sh<Ctx>>(#[trigger] logs[i], p),
    ensures end == network::<Ctx>(y, ms),
{
    hide(Driver::wf);
    hide(Machine::ok);
    let f = faulty::<Sh<Ctx>>(y);
    let net = network::<Ctx>(y, ms);
    let l = logs[ms.len() as int];
    assert forall|p: Msg<Sh<Ctx>>| #[trigger] end.contains(p) <==> net.contains(p) by {
        lemma_said_outs::<Sh<Ctx>>(l, p);
        assert(said::<Sh<Ctx>>(l, p) <==> ps.contains(p));
        if end.contains(p) {
            let i = choose|i: int| 0 <= i <= y.procs.len() && said::<Sh<Ctx>>(#[trigger] logs[i], p);
            if i < ms.len() {
                assert(plays::<Ctx>(y, i, ms[i]));
                lemma_gave::<Ctx>(ms[i]);
                assert(gave_out::<Ctx>(ms[i], p));
            } else {
                let j = choose|j: int| 0 <= j < ms.len() && (#[trigger] ms[j]).driver.heard().contains(p);
                assert(plays::<Ctx>(y, j, ms[j]));
                lemma_gave::<Ctx>(ms[j]);
                assert(took_in::<Ctx>(ms[j], p));
            }
        }
        if exists|i: int| 0 <= i < ms.len() && gave_out::<Ctx>(#[trigger] ms[i], p) {
            let i = choose|i: int| 0 <= i < ms.len() && gave_out::<Ctx>(#[trigger] ms[i], p);
            assert(plays::<Ctx>(y, i, ms[i]));
            lemma_gave::<Ctx>(ms[i]);
            assert(said::<Sh<Ctx>>(logs[i], p));
        }
        if f(p.from()) && exists|i: int| 0 <= i < ms.len() && took_in::<Ctx>(#[trigger] ms[i], p) {
            let i = choose|i: int| 0 <= i < ms.len() && took_in::<Ctx>(#[trigger] ms[i], p);
            assert(plays::<Ctx>(y, i, ms[i]));
            lemma_gave::<Ctx>(ms[i]);
            assert(ms[i].driver.heard().contains(p));
            assert(ps.contains(p));
            assert(said::<Sh<Ctx>>(logs[ms.len() as int], p));
        }
    }
    assert(end =~= net);
}

/// What the state the behavior ends in says of each machine's own fields and outputs.
proof fn lemma_machine_safe<Ctx: Context>(y: Sys<Sh<Ctx>>, net: ISet<Msg<Sh<Ctx>>>, i: int, m: Machine<Ctx>)
    requires
        0 <= i < y.procs.len(), plays::<Ctx>(y, i, m), node_inv::<Sh<Ctx>>(y, net, y.procs[i], m.driver.st()), no_split::<Sh<Ctx>>(m.driver.me(), m.driver.st()),
        forall|p: Msg<Sh<Ctx>>| gave_out::<Ctx>(m, p) ==> #[trigger] net.contains(p),
    ensures
        votes_once::<Ctx>(m), on_quorums::<Ctx>(y, net, m), obeys_lock::<Ctx>(y, net, m), nothing_undone::<Ctx>(m.driver),
        announced::<Ctx>(m), m.driver.st().decision == at_v::<Ctx>(m.driver.round_state.decision),
{
    assert(m.driver.wf()) by { lemma_gave::<Ctx>(m); }
    assert(announced::<Ctx>(m)) by {
        lemma_gave::<Ctx>(m);
        let d = m.driver;
        assert forall|u: int| 0 <= u < m.gave@@.len() implies (#[trigger] m.gave@@[u] matches Output::Decide(r, p) ==>
            (d.round_state.decision matches Some(x) && x.value == p.value && x.round == p.round)) by {
            if let Output::Decide(r, p) = m.gave@@[u] {
                assert(d.handed()[u] == lower::<Ctx>(m.gave@@[u]));
                assert(decided_as::<Sh<Ctx>>(d.handed(), d.st()));
                lemma_rv(d.round_state.decision->Some_0.round, p.round);
            }
        }
    }
    let a = y.procs[i];
    let d = m.driver;
    let os = m.gave@@;
    lemma_gave::<Ctx>(m);
    // a vote among the outputs is on the network, and is all that its reading says
    assert forall|u: int| 0 <= u < os.len() implies (#[trigger] os[u] matches Output::Vote(v) ==> sent_by::<Sh<Ctx>>(net, a, vote_v::<Ctx>(v)) && v == vote_of::<Ctx>(vote_v::<Ctx>(v))) by {
        if let Output::Vote(v) = os[u] {
            let p = Msg::<Sh<Ctx>>::Vote(vote_v::<Ctx>(v));
            assert(d.handed()[u] == lower::<Ctx>(os[u]));
            assert(os[u] == raise::<Ctx>(d.me().height, d.handed()[u]));
            assert(own_words::<Sh<Ctx>>(d.handed(), d.me()));
            assert(gave_out::<Ctx>(m, p));
            assert(net.contains(p));
        }
    }
    assert(votes_once::<Ctx>(m)) by {
        assert forall|u: int, v: int| 0 <= u < os.len() && 0 <= v < os.len() implies
            (#[trigger] os[u] matches Output::Vote(x) ==> (#[trigger] os[v] matches Output::Vote(z) ==> (x.typ == z.typ && x.round == z.round ==> x == z))) by {
            if let Output::Vote(x) = os[u] { if let Output::Vote(z) = os[v] {
                if x.typ == z.typ && x.round == z.round {
                    assert(sent_by::<Sh<Ctx>>(net, a, vote_v::<Ctx>(x)) && sent_by::<Sh<Ctx>>(net, a, vote_v::<Ctx>(z)));
                }
            } }
        }
    }
    assert(on_quorums::<Ctx>(y, net, m)) by {
        assert forall|u: int| 0 <= u < os.len() implies (#[trigger] os[u] matches Output::Vote(x) ==>
            (x.typ == VoteType::Precommit ==> (x.value matches NilOrVal::Val(id) ==> polka::<Sh<Ctx>>(y, net, rv(x.round), id)))) by {
            if let Output::Vote(x) = os[u] { assert(sent_by::<Sh<Ctx>>(net, a, vote_v::<Ctx>(x))); }
        }
        assert(same::<Ctx>(d.round_state, d.st()));
    }
    assert(obeys_lock::<Ctx>(y, net, m)) by {
        assert forall|u: int, v: int| 0 <= u < os.len() && 0 <= v < os.len() implies
            (#[trigger] os[u] matches Output::Vote(x) ==> (#[trigger] os[v] matches Output::Vote(z) ==>
                (x.typ == VoteType::Precommit && z.typ == VoteType::Prevote && rv(x.round) < rv(z.round) ==>
                    (x.value matches NilOrVal::Val(p) ==> (z.value matches NilOrVal::Val(q) ==>
                        (p != q ==> polka_in::<Sh<Ctx>>(y, net, rv(x.round), rv(z.round), q))))))) by {
            if let Output::Vote(x) = os[u] { if let Output::Vote(z) = os[v] {
                assert(sent_by::<Sh<Ctx>>(net, a, vote_v::<Ctx>(x)) && sent_by::<Sh<Ctx>>(net, a, vote_v::<Ctx>(z)));
            } }
        }
    }
}

/// Where the machines are, as a state of the specification.
spec fn ends_at<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, e: DState<Sh<Ctx>>) -> bool {
    &&& e.nodes.len() == ms.len() && e.net == network::<Ctx>(y, ms)
    &&& forall|i: int| 0 <= i < ms.len() ==> #[trigger] e.nodes[i] == ms[i].driver.st()
}

/// What the faulty validators' log hands out is what they said.
proof fn lemma_spoke<D: Dom>(l: Log<D>, ps: Seq<Msg<D>>)
    requires outs::<D>(l) == ps.map_values(|p: Msg<D>| Out::<D>::Net(p)),
    ensures forall|p: Msg<D>| #[trigger] outs::<D>(l).contains(Out::Net(p)) <==> ps.contains(p),
{
    let xs = outs::<D>(l);
    assert forall|p: Msg<D>| #[trigger] xs.contains(Out::Net(p)) <==> ps.contains(p) by {
        if ps.contains(p) { let k = choose|k: int| 0 <= k < ps.len() && ps[k] == p; assert(xs[k] == Out::<D>::Net(p)); }
        if xs.contains(Out::Net(p)) { let k = choose|k: int| 0 <= k < xs.len() && xs[k] == Out::<D>::Net(p); assert(ps[k] == p); }
    }
}

/// The state after every segment of every log.
proof fn lemma_last<D: Dom>(y: Sys<D>, logs: Seq<Log<D>>, sched: Seq<int>, e: DState<D>)
    requires
        gc::certs_ok::<Tm<D>>(y, logs), gc::sched_ok::<Tm<D>>(y, logs, sched), gc::causal::<Tm<D>>(y, logs, sched),
        forall|i: int| 0 <= i < Tm::<D>::n(y) ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<Tm<D>>(logs[i]),
        e == gc::ds_at::<Tm<D>>(y, logs, sched, sched.len() as int),
    ensures
        e.nodes.len() == y.procs.len(),
        forall|i: int| 0 <= i < y.procs.len() ==> #[trigger] e.nodes[i] == replay_from::<Tm<D>>(init_node::<D>(), logs[i]),
        forall|m: Msg<D>| #[trigger] e.net.contains(m) <==> exists|i: int| 0 <= i <= y.procs.len() && said::<D>(#[trigger] logs[i], m),
{
    hide(gc::ds_at);
    assert forall|i: int| 0 <= i <= y.procs.len() implies #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<Tm<D>>(logs[i]) by {
        assert(0 <= i < Tm::<D>::n(y));
    }
    lemma_end::<D>(y, logs, sched);
}

/// Every state of a behavior is safe.
proof fn lemma_always_safe<D: Dom>(y: Sys<D>, b: Seq<DState<D>>)
    requires sys_ok::<D>(y), is_behavior::<D>(y, b),
    ensures forall|k: int| 0 <= k < b.len() ==> inv::<D>(y, #[trigger] b[k]) && agreement::<D>(b[k]),
{
    hide(is_behavior);
    hide(inv);
    assert forall|k: int| 0 <= k < b.len() implies inv::<D>(y, #[trigger] b[k]) && agreement::<D>(b[k]) by { theorem_safety::<D>(y, b, k); }
}

/// The logs' behavior ends where the machines are.
proof fn lemma_ends<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, logs: Seq<Log<Sh<Ctx>>>, ps: Seq<Msg<Sh<Ctx>>>, sched: Seq<int>)
    requires
        ms.len() == y.procs.len(), forall|i: int| 0 <= i < ms.len() ==> plays::<Ctx>(y, i, #[trigger] ms[i]),
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] logs[i] == ms[i].driver.log@@,
        forall|p: Msg<Sh<Ctx>>| #[trigger] outs::<Sh<Ctx>>(logs[ms.len() as int]).contains(Out::Net(p)) <==> ps.contains(p),
        forall|p: Msg<Sh<Ctx>>| #[trigger] ps.contains(p) <==> faulty::<Sh<Ctx>>(y)(p.from()) && exists|i: int| 0 <= i < ms.len() && (#[trigger] ms[i]).driver.heard().contains(p),
        gc::certs_ok::<Tm<Sh<Ctx>>>(y, logs), gc::sched_ok::<Tm<Sh<Ctx>>>(y, logs, sched), gc::causal::<Tm<Sh<Ctx>>>(y, logs, sched),
        forall|i: int| 0 <= i < Tm::<Sh<Ctx>>::n(y) ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<Tm<Sh<Ctx>>>(logs[i]),
    ensures ends_at::<Ctx>(y, ms, gc::ds_at::<Tm<Sh<Ctx>>>(y, logs, sched, sched.len() as int)),
{
    hide(Driver::wf);
    hide(Machine::ok);
    let e = gc::ds_at::<Tm<Sh<Ctx>>>(y, logs, sched, sched.len() as int);
    lemma_last::<Sh<Ctx>>(y, logs, sched, e);
    assert forall|i: int| 0 <= i < ms.len() implies #[trigger] e.nodes[i] == ms[i].driver.st() by {
        assert(plays::<Ctx>(y, i, ms[i]));
        lemma_gave::<Ctx>(ms[i]);
        lemma_wf_log::<Ctx>(ms[i].driver);
        assert(logs[i] == ms[i].driver.log@@);
    }
    lemma_ends_with::<Ctx>(y, ms, logs, ps, e.net);
}

/// The machines' calls make a behavior, which ends where the machines are.
proof fn lemma_composed<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (b: Seq<DState<Sh<Ctx>>>)
    requires premises::<Ctx>(y, ms, ts, te),
    ensures is_behavior::<Sh<Ctx>>(y, b), ends_at::<Ctx>(y, ms, b.last()),
{
    hide(plays);
    hide(delivered);
    hide(gx::exec_ok);
    hide(gx::net_ok);
    let f = faulty::<Sh<Ctx>>(y);
    // the faulty validators, first: everything that was ever received from them
    let ps = faulty_said::<Ctx>(y, ms);
    assert forall|k: int| 0 <= k < ps.len() implies f((#[trigger] ps[k]).from()) by { assert(ps.contains(ps[k])); }
    let tracked g = speak::<Sh<Ctx>>(f, ps);
    let l = g@;
    lemma_spoke::<Sh<Ctx>>(l, ps);
    let now = before_all(ts);
    let runs = all_runs::<Ctx>(y, ms, ts, te, l, now);
    let logs = gx::finals(runs);
    lemma_net_ok::<Ctx>(y, ms, ts, te, l, now);
    lemma_exec_ok::<Ctx>(y, ms, ts, te, l, now);
    let sched = gx::theorem_exec_run::<Tm<Sh<Ctx>>, TmWire>(TmWire, y, runs);
    let b = gc::behavior_of::<Tm<Sh<Ctx>>>(y, logs, sched);
    lemma_ends::<Ctx>(y, ms, logs, ps, sched);
    assert(is_behavior::<Sh<Ctx>>(y, b)) by {
        assert forall|k: int| 0 <= k < b.len() - 1 implies dnext::<Sh<Ctx>>(y, #[trigger] b[k], b[k + 1]) by {}
    }
    b
}

/// What a safe state says of the machines that are in it.
proof fn lemma_all_safe<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, e: DState<Sh<Ctx>>)
    requires
        sys_ok::<Sh<Ctx>>(y), ms.len() == y.procs.len(), forall|i: int| 0 <= i < ms.len() ==> plays::<Ctx>(y, i, #[trigger] ms[i]),
        ends_at::<Ctx>(y, ms, e), inv::<Sh<Ctx>>(y, e), agreement::<Sh<Ctx>>(e),
    ensures
        agree::<Ctx>(ms),
        forall|i: int| 0 <= i < ms.len() ==> votes_once::<Ctx>(#[trigger] ms[i]) && on_quorums::<Ctx>(y, network::<Ctx>(y, ms), ms[i]) && obeys_lock::<Ctx>(y, network::<Ctx>(y, ms), ms[i]),
        forall|i: int| 0 <= i < ms.len() ==> never_loses::<Ctx>(#[trigger] ms[i]) && nothing_undone::<Ctx>(ms[i].driver) && catches_up::<Ctx>(ms[i]),
        forall|i: int| 0 <= i < ms.len() ==> (#[trigger] ms[i]).driver.state() == ms[i].driver.st() && ms[i].driver.wf(),
{
    hide(Driver::wf);
    hide(Machine::ok);
    let net = network::<Ctx>(y, ms);
    assert forall|i: int| 0 <= i < ms.len() implies votes_once::<Ctx>(#[trigger] ms[i]) && on_quorums::<Ctx>(y, net, ms[i]) && obeys_lock::<Ctx>(y, net, ms[i])
        && never_loses::<Ctx>(ms[i]) && nothing_undone::<Ctx>(ms[i].driver) && catches_up::<Ctx>(ms[i]) && announced::<Ctx>(ms[i]) && ms[i].driver.st().decision == at_v::<Ctx>(ms[i].driver.round_state.decision)
        && ms[i].driver.state() == ms[i].driver.st() && ms[i].driver.wf() by {
        assert(plays::<Ctx>(y, i, ms[i]));
        assert(e.nodes[i] == ms[i].driver.st());
        assert(node_inv::<Sh<Ctx>>(y, e.net, y.procs[i], e.nodes[i]));
        lemma_no_split::<Sh<Ctx>>(y, e, i);
        assert forall|p: Msg<Sh<Ctx>>| gave_out::<Ctx>(ms[i], p) implies #[trigger] net.contains(p) by {}
        lemma_machine_safe::<Ctx>(y, net, i, ms[i]);
        lemma_never_loses::<Ctx>(ms[i]);
        lemma_catches_up::<Ctx>(ms[i]);
        lemma_gave::<Ctx>(ms[i]);
        lemma_wf_log::<Ctx>(ms[i].driver);
    }
    assert(agree::<Ctx>(ms)) by {
        assert forall|i: int, j: int| 0 <= i < ms.len() && 0 <= j < ms.len()
            && (#[trigger] ms[i]).driver.round_state.decision is Some && (#[trigger] ms[j]).driver.round_state.decision is Some
            implies ms[i].driver.round_state.decision->Some_0.value.spec_id() == ms[j].driver.round_state.decision->Some_0.value.spec_id() by {
            assert(votes_once::<Ctx>(ms[i]) && votes_once::<Ctx>(ms[j]));
            assert(e.nodes[i] == ms[i].driver.st() && e.nodes[j] == ms[j].driver.st());
        }
    }
}

pub proof fn theorem_exec_malachite<Ctx: Context>(y: Sys<Sh<Ctx>>, ms: Seq<Machine<Ctx>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (b: Seq<DState<Sh<Ctx>>>)
    requires
        sys_ok::<Sh<Ctx>>(y), ms.len() == y.procs.len(),
        forall|i: int| 0 <= i < ms.len() ==> plays::<Ctx>(y, i, #[trigger] ms[i]),
        one_at_a_time::<Ctx>(ms, ts, te), delivered::<Ctx>(y, ms, ts, te),
    ensures
        // together the calls are a behavior of the adapted Algorithm 1 among Byzantine validators, safe at every step
        is_behavior::<Sh<Ctx>>(y, b),
        forall|k: int| 0 <= k < b.len() ==> inv::<Sh<Ctx>>(y, #[trigger] b[k]) && agreement::<Sh<Ctx>>(b[k]),
        // it ends where the drivers are now, and with everything they sent and took in
        b.last().nodes.len() == ms.len(),
        forall|i: int| 0 <= i < ms.len() ==> #[trigger] b.last().nodes[i] == ms[i].driver.state() && ms[i].driver.wf(),
        b.last().net == network::<Ctx>(y, ms),
        // so, of the drivers' fields and of what they handed out
        agree::<Ctx>(ms),
        unique_ids::<Ctx>() ==> agree_values::<Ctx>(ms),
        forall|i: int| 0 <= i < ms.len() ==> votes_once::<Ctx>(#[trigger] ms[i]) && on_quorums::<Ctx>(y, network::<Ctx>(y, ms), ms[i]) && obeys_lock::<Ctx>(y, network::<Ctx>(y, ms), ms[i]),
        forall|i: int| 0 <= i < ms.len() ==> never_loses::<Ctx>(#[trigger] ms[i]) && nothing_undone::<Ctx>(ms[i].driver) && catches_up::<Ctx>(ms[i]),
        // and whatever they show, signed messages and certificates, their calls brought
        forall|i: int| 0 <= i < ms.len() ==> shows_only_given::<Ctx>(#[trigger] ms[i]),
        // and what is to be stored of what their calls brought, they hold
        forall|i: int| 0 <= i < ms.len() ==> forgets_nothing::<Ctx>(#[trigger] ms[i]),
{
    hide(shows_only_given);
    hide(forgets_nothing);
    hide(unique_ids);
    hide(agree_values);
    assert forall|i: int| 0 <= i < ms.len() implies shows_only_given::<Ctx>(#[trigger] ms[i]) && forgets_nothing::<Ctx>(ms[i]) by {
        assert(plays::<Ctx>(y, i, ms[i]));
        lemma_shows_only_given::<Ctx>(ms[i]);
        lemma_forgets_nothing::<Ctx>(ms[i]);
    }
    let b = lemma_composed::<Ctx>(y, ms, ts, te);
    lemma_always_safe::<Sh<Ctx>>(y, b);
    assert(inv::<Sh<Ctx>>(y, b[b.len() - 1]) && agreement::<Sh<Ctx>>(b[b.len() - 1]));
    lemma_all_safe::<Ctx>(y, ms, b.last());
    lemma_values::<Ctx>(ms);
    b
}

} // verus!
