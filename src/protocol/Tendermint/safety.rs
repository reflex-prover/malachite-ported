//! Safety of the distributed system, for any fault bound met by `sys_ok`.
//!
//! - `agreement`: no two correct processes decide different values, whatever rounds they decide in;
//! - `one_vote`: a correct process sends at most one prevote and one precommit in a round;
//! - `lock_rule`: a correct process that precommitted a value prevotes (and so precommits) a different one later only
//!   if two thirds of the voting power prevoted that one at the round of the precommit or after;
//! - `keeps`: no step loses or lowers a process's lock, valid value or decision, or takes it back to an earlier round.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;

verus! {

/// The votes on the network.
pub open spec fn net_votes<D: Dom>(net: ISet<Msg<D>>) -> ISet<Vote<D>> {
    ISet::new(|v: Vote<D>| net.contains(Msg::Vote(v)))
}

/// `2f + 1` prevotes for `id` at round `r` were sent.
pub open spec fn polka<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, r: int, id: D::Id) -> bool {
    has_quorum::<D>(y.vals, net_votes::<D>(net), Kind::Prevote, y.height, r, Some(id))
}

/// `2f + 1` precommits for `id` at round `r` were sent.
pub open spec fn commits<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, r: int, id: D::Id) -> bool {
    has_quorum::<D>(y.vals, net_votes::<D>(net), Kind::Precommit, y.height, r, Some(id))
}

/// `v` is a vote process `a` sent.
pub open spec fn sent_by<D: Dom>(net: ISet<Msg<D>>, a: D::Addr, v: Vote<D>) -> bool {
    net.contains(Msg::Vote(v)) && v.from == a
}

/// The step a vote of this kind leaves its sender in.
pub open spec fn after_vote(k: Kind) -> int { match k { Kind::Prevote => 2, Kind::Precommit => 3 } }

/// One prevote and one precommit in a round.
pub open spec fn one_vote<D: Dom>(net: ISet<Msg<D>>, a: D::Addr) -> bool {
    forall|v: Vote<D>, w: Vote<D>| #[trigger] sent_by::<D>(net, a, v) && #[trigger] sent_by::<D>(net, a, w) && v.kind == w.kind && v.round == w.round
        ==> v == w
}

/// A polka for `id` at some round in `[lo, hi)`.
pub open spec fn polka_in<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, lo: int, hi: int, id: D::Id) -> bool {
    exists|r: int| lo <= r < hi && #[trigger] polka::<D>(y, net, r, id)
}

/// The lock rule: `v` a precommit for one value, `w` a later prevote for another.
pub open spec fn lock_rule<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, a: D::Addr) -> bool {
    forall|v: Vote<D>, w: Vote<D>| #[trigger] sent_by::<D>(net, a, v) && #[trigger] sent_by::<D>(net, a, w)
        && v.kind == Kind::Precommit && w.kind == Kind::Prevote && v.round < w.round
        && v.id is Some && w.id is Some && v.id != w.id
        ==> polka_in::<D>(y, net, v.round, w.round, w.id->Some_0)
}

/// A lock or a valid value: from a polka, not of a round later than the process's.
pub open spec fn at_ok<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, s: Node<D>, l: At<D>) -> bool {
    &&& 0 <= l.round <= s.round
    &&& l.round == s.round ==> rank(s.step) >= 3
    &&& polka::<D>(y, net, l.round, D::id(l.value))
}

pub open spec fn node_inv<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, a: D::Addr, s: Node<D>) -> bool {
    &&& 0 <= s.round
    &&& forall|v: Vote<D>| #[trigger] s.votes.contains(v) ==> net.contains(Msg::Vote(v))
    &&& forall|v: Vote<D>| #[trigger] sent_by::<D>(net, a, v) ==> {
        &&& v.height == y.height && 0 <= v.round <= s.round
        &&& v.round == s.round ==> rank(s.step) >= after_vote(v.kind)
        &&& v.kind == Kind::Precommit && v.id is Some ==> polka::<D>(y, net, v.round, v.id->Some_0) && s.locked is Some && v.round <= s.locked->Some_0.round
    }
    &&& one_vote::<D>(net, a)
    &&& lock_rule::<D>(y, net, a)
    &&& s.locked matches Some(l) ==> at_ok::<D>(y, net, s, l) && s.valid is Some && l.round <= s.valid->Some_0.round
    &&& s.valid matches Some(l) ==> at_ok::<D>(y, net, s, l)
    &&& s.decision matches Some(d) ==> commits::<D>(y, net, d.round, D::id(d.value))
    &&& s.decision is Some <==> s.step == Step::Commit
}

pub open spec fn inv<D: Dom>(y: Sys<D>, ds: DState<D>) -> bool {
    &&& ds.nodes.len() == y.procs.len()
    &&& forall|i: int| 0 <= i < y.procs.len() ==> node_inv::<D>(y, ds.net, y.procs[i], #[trigger] ds.nodes[i])
}

/// No two correct processes decide different values.
pub open spec fn agreement<D: Dom>(ds: DState<D>) -> bool {
    forall|i: int, j: int| 0 <= i < ds.nodes.len() && 0 <= j < ds.nodes.len()
        && (#[trigger] ds.nodes[i]).decision is Some && (#[trigger] ds.nodes[j]).decision is Some
        ==> D::id(ds.nodes[i].decision->Some_0.value) == D::id(ds.nodes[j].decision->Some_0.value)
}

/// What `Node`'s history never takes back.
pub open spec fn keeps<D: Dom>(s: Node<D>, s_: Node<D>) -> bool {
    &&& s.round <= s_.round
    &&& s.round == s_.round ==> rank(s.step) <= rank(s_.step)
    &&& s.locked matches Some(l) ==> s_.locked is Some && (s_.locked == s.locked || l.round < s_.locked->Some_0.round)
    &&& s.valid matches Some(l) ==> s_.valid is Some && l.round <= s_.valid->Some_0.round
    &&& s.decision is Some ==> s_.decision == s.decision
}

// ---------------------------------------------------------------
// The network only grows
// ---------------------------------------------------------------

pub proof fn lemma_quorum_grows<D: Dom>(vals: Seq<(D::Addr, nat)>, a: ISet<Vote<D>>, b: ISet<Vote<D>>, k: Kind, h: D::Height, r: int, id: Option<D::Id>)
    requires has_quorum::<D>(vals, a, k, h, r, id), forall|v: Vote<D>| #[trigger] a.contains(v) ==> b.contains(v),
    ensures has_quorum::<D>(vals, b, k, h, r, id),
{
    lemma_power_mono(vals, voters::<D>(a, k, h, r, id), voters::<D>(b, k, h, r, id));
}

pub proof fn lemma_net_grows<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, net_: ISet<Msg<D>>)
    requires forall|m: Msg<D>| #[trigger] net.contains(m) ==> net_.contains(m),
    ensures
        forall|r: int, id: D::Id| #[trigger] polka::<D>(y, net, r, id) ==> polka::<D>(y, net_, r, id),
        forall|r: int, id: D::Id| #[trigger] commits::<D>(y, net, r, id) ==> commits::<D>(y, net_, r, id),
{
    assert forall|r: int, id: D::Id| #[trigger] polka::<D>(y, net, r, id) implies polka::<D>(y, net_, r, id) by {
        lemma_quorum_grows::<D>(y.vals, net_votes::<D>(net), net_votes::<D>(net_), Kind::Prevote, y.height, r, Some(id));
    }
    assert forall|r: int, id: D::Id| #[trigger] commits::<D>(y, net, r, id) implies commits::<D>(y, net_, r, id) by {
        lemma_quorum_grows::<D>(y.vals, net_votes::<D>(net), net_votes::<D>(net_), Kind::Precommit, y.height, r, Some(id));
    }
}

/// A process keeps its invariant while others send.
proof fn lemma_others<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, net_: ISet<Msg<D>>, a: D::Addr, s: Node<D>)
    requires
        node_inv::<D>(y, net, a, s),
        forall|m: Msg<D>| #[trigger] net.contains(m) ==> net_.contains(m),
        forall|v: Vote<D>| #[trigger] sent_by::<D>(net_, a, v) ==> sent_by::<D>(net, a, v),
    ensures node_inv::<D>(y, net_, a, s),
{
    lemma_net_grows::<D>(y, net, net_);
    assert(lock_rule::<D>(y, net_, a)) by {
        assert forall|v: Vote<D>, w: Vote<D>| #[trigger] sent_by::<D>(net_, a, v) && #[trigger] sent_by::<D>(net_, a, w)
            && v.kind == Kind::Precommit && w.kind == Kind::Prevote && v.round < w.round
            && v.id is Some && w.id is Some && v.id != w.id
            implies polka_in::<D>(y, net_, v.round, w.round, w.id->Some_0) by {
            assert(sent_by::<D>(net, a, v) && sent_by::<D>(net, a, w));
            let r = choose|r: int| v.round <= r < w.round && #[trigger] polka::<D>(y, net, r, w.id->Some_0);
            assert(polka::<D>(y, net_, r, w.id->Some_0));
        }
    }
}

// ---------------------------------------------------------------
// One process's step
// ---------------------------------------------------------------

/// What a process receives was sent, so what it sees was sent.
proof fn lemma_seen<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, s: Node<D>, k: Kind, r: int, id: Option<D::Id>)
    requires
        forall|v: Vote<D>| #[trigger] s.votes.contains(v) ==> net.contains(Msg::Vote(v)),
        has_quorum::<D>(y.vals, s.votes, k, y.height, r, id),
    ensures has_quorum::<D>(y.vals, net_votes::<D>(net), k, y.height, r, id),
{
    lemma_quorum_grows::<D>(y.vals, s.votes, net_votes::<D>(net), k, y.height, r, id);
}

/// The process that casts the vote `v` keeps its invariant: `v` is new in its round, and follows the lock.
proof fn lemma_cast<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, net_: ISet<Msg<D>>, a: D::Addr, s: Node<D>, s_: Node<D>, v: Vote<D>)
    requires
        node_inv::<D>(y, net, a, s),
        net_ == net.insert(Msg::Vote(v)),
        v.from == a, v.height == y.height, v.round == s.round,
        rank(s.step) < after_vote(v.kind), s.step == Step::Propose || s.step == Step::Prevote,
        rank(s_.step) == after_vote(v.kind), s_.step != Step::Commit,
        s_.round == s.round, s_.votes == s.votes, s_.decision == s.decision,
        // a prevote follows the lock
        v.kind == Kind::Prevote ==> s_.locked == s.locked && s_.valid == s.valid
            && (v.id is Some && s.locked is Some && D::id(s.locked->Some_0.value) != v.id->Some_0 ==>
                polka_in::<D>(y, net, s.locked->Some_0.round, s.round, v.id->Some_0)),
        // a precommit for a value locks it
        v.kind == Kind::Precommit && v.id is None ==> s_.locked == s.locked && s_.valid == s.valid,
        v.kind == Kind::Precommit && v.id is Some ==> polka::<D>(y, net, s.round, v.id->Some_0)
            && s_.locked is Some && s_.locked == s_.valid && s_.locked->Some_0.round == s.round
            && D::id(s_.locked->Some_0.value) == v.id->Some_0,
    ensures node_inv::<D>(y, net_, a, s_),
{
    lemma_net_grows::<D>(y, net, net_);
    assert forall|w: Vote<D>| #[trigger] sent_by::<D>(net_, a, w) implies w == v || sent_by::<D>(net, a, w) by {}
    assert(one_vote::<D>(net_, a)) by {
        assert forall|p: Vote<D>, q: Vote<D>| #[trigger] sent_by::<D>(net_, a, p) && #[trigger] sent_by::<D>(net_, a, q) && p.kind == q.kind && p.round == q.round
            implies p == q by {
            // an old vote of this kind is of an earlier round: its round would leave the process past this step
            assert(p == v || sent_by::<D>(net, a, p));
            assert(q == v || sent_by::<D>(net, a, q));
        }
    }
    assert(lock_rule::<D>(y, net_, a)) by {
        assert forall|p: Vote<D>, q: Vote<D>| #[trigger] sent_by::<D>(net_, a, p) && #[trigger] sent_by::<D>(net_, a, q)
            && p.kind == Kind::Precommit && q.kind == Kind::Prevote && p.round < q.round
            && p.id is Some && q.id is Some && p.id != q.id
            implies polka_in::<D>(y, net_, p.round, q.round, q.id->Some_0) by {
            assert(p == v || sent_by::<D>(net, a, p));
            assert(q == v || sent_by::<D>(net, a, q));
            if p == v {
                // the votes sent before are of no later round
                assert(false);
            } else if q == v {
                let l = s.locked->Some_0;
                assert(p.round <= l.round);
                if D::id(l.value) == q.id->Some_0 {
                    assert(polka::<D>(y, net_, l.round, q.id->Some_0));
                } else {
                    let r = choose|r: int| l.round <= r < s.round && #[trigger] polka::<D>(y, net, r, v.id->Some_0);
                    assert(polka::<D>(y, net_, r, q.id->Some_0));
                }
            } else {
                let r = choose|r: int| p.round <= r < q.round && #[trigger] polka::<D>(y, net, r, q.id->Some_0);
                assert(polka::<D>(y, net_, r, q.id->Some_0));
            }
        }
    }
}

/// The process whose rule it is keeps its invariant.
proof fn lemma_rule_keeps<D: Dom>(y: Sys<D>, net: ISet<Msg<D>>, net_: ISet<Msg<D>>, i: int, s: Node<D>, s_: Node<D>, l: Label<D>, out: Seq<Out<D>>)
    requires
        0 <= i < y.procs.len(),
        node_inv::<D>(y, net, y.procs[i], s),
        rule::<D>(me_of::<D>(y, i), s, l, s_, out),
        takes::<D>(l) matches Some(m) ==> net.contains(m),
        net_ == net.union(net_of::<D>(out)),
    ensures
        node_inv::<D>(y, net_, y.procs[i], s_),
        keeps::<D>(s, s_),
        forall|m: Msg<D>| #[trigger] net_.contains(m) && !net.contains(m) ==> m.from() == y.procs[i],
{
    let a = y.procs[i];
    let c = me_of::<D>(y, i);
    lemma_net_grows::<D>(y, net, net_);
    if out.len() == 1 && out[0] is Net && out[0]->Net_0 is Vote {
        let v = out[0]->Net_0->Vote_0;
        assert(net_ =~= net.insert(Msg::Vote(v))) by {
            assert forall|m: Msg<D>| out.contains(Out::Net(m)) <==> m == Msg::Vote(v) by {
                assert(out[0] == Out::<D>::Net(Msg::Vote(v)));
            }
        }
        match l {
            Label::PrevoteAgain(p, ok) => {
                lemma_seen::<D>(y, net, s, Kind::Prevote, p.pol, Some(D::id(p.value)));
                assert(polka::<D>(y, net, p.pol, D::id(p.value)));
            },
            Label::PolkaForValue(p) => {
                lemma_seen::<D>(y, net, s, Kind::Prevote, s.round, Some(D::id(p.value)));
                assert(polka::<D>(y, net, s.round, D::id(p.value)));
            },
            _ => {},
        }
        lemma_cast::<D>(y, net, net_, a, s, s_, v);
    } else {
        // no vote was sent
        assert forall|v: Vote<D>| #[trigger] sent_by::<D>(net_, a, v) implies sent_by::<D>(net, a, v) by {
            if !net.contains(Msg::Vote(v)) {
                let k = choose|k: int| 0 <= k < out.len() && out[k] == Out::<D>::Net(Msg::Vote(v));
                assert(out[k] is Net);
            }
        }
        lemma_others::<D>(y, net, net_, a, s);
        assert forall|v: Vote<D>| #[trigger] s_.votes.contains(v) implies net_.contains(Msg::Vote(v)) by {
            if !s.votes.contains(v) { assert(takes::<D>(l) == Some(Msg::Vote(v))); }
        }
        match l {
            Label::PolkaForValue(p) => {
                lemma_seen::<D>(y, net, s, Kind::Prevote, s.round, Some(D::id(p.value)));
                assert(polka::<D>(y, net, s.round, D::id(p.value)));
                assert(polka::<D>(y, net_, s.round, D::id(p.value)));
            },
            Label::Decide(p) => {
                lemma_seen::<D>(y, net, s, Kind::Precommit, p.round, Some(D::id(p.value)));
                assert(commits::<D>(y, net, p.round, D::id(p.value)));
            },
            Label::DecideFromPeer(p) => {
                lemma_seen::<D>(y, net, s, Kind::Precommit, p.round, Some(D::id(p.value)));
                assert(commits::<D>(y, net, p.round, D::id(p.value)));
            },
            _ => {},
        }
        assert(s_.locked matches Some(q) ==> at_ok::<D>(y, net_, s_, q));
        assert(s_.valid matches Some(q) ==> at_ok::<D>(y, net_, s_, q));
        assert(one_vote::<D>(net_, a) && lock_rule::<D>(y, net_, a));
    }
}

// ---------------------------------------------------------------
// The system's step
// ---------------------------------------------------------------

pub proof fn lemma_init_inv<D: Dom>(y: Sys<D>)
    ensures inv::<D>(y, dinit::<D>(y)),
{
    let ds = dinit::<D>(y);
    assert forall|i: int| 0 <= i < y.procs.len() implies node_inv::<D>(y, ds.net, y.procs[i], #[trigger] ds.nodes[i]) by {}
}

pub proof fn lemma_proc_step<D: Dom>(y: Sys<D>, ds: DState<D>, ds_: DState<D>, i: int, l: Label<D>, out: Seq<Out<D>>)
    requires sys_ok::<D>(y), inv::<D>(y, ds), proc_step::<D>(y, ds, ds_, i, l, out),
    ensures inv::<D>(y, ds_), forall|j: int| 0 <= j < y.procs.len() ==> keeps::<D>(#[trigger] ds.nodes[j], ds_.nodes[j]),
{
    lemma_rule_keeps::<D>(y, ds.net, ds_.net, i, ds.nodes[i], ds_.nodes[i], l, out);
    assert forall|j: int| 0 <= j < y.procs.len() implies node_inv::<D>(y, ds_.net, y.procs[j], #[trigger] ds_.nodes[j]) && keeps::<D>(ds.nodes[j], ds_.nodes[j]) by {
        if j != i {
            assert(ds_.nodes[j] == ds.nodes[j]);
            assert(y.procs[i] != y.procs[j]);
            lemma_others::<D>(y, ds.net, ds_.net, y.procs[j], ds.nodes[j]);
        }
    }
}

pub proof fn lemma_faulty_step<D: Dom>(y: Sys<D>, ds: DState<D>, ds_: DState<D>, m: Msg<D>)
    requires sys_ok::<D>(y), inv::<D>(y, ds), faulty_step::<D>(y, ds, ds_, m),
    ensures inv::<D>(y, ds_), forall|j: int| 0 <= j < y.procs.len() ==> keeps::<D>(#[trigger] ds.nodes[j], ds_.nodes[j]),
{
    assert forall|j: int| 0 <= j < y.procs.len() implies node_inv::<D>(y, ds_.net, y.procs[j], #[trigger] ds_.nodes[j]) && keeps::<D>(ds.nodes[j], ds_.nodes[j]) by {
        assert(ds_.nodes[j] == ds.nodes[j]);
        assert(y.procs.contains(y.procs[j]));
        lemma_others::<D>(y, ds.net, ds_.net, y.procs[j], ds.nodes[j]);
    }
}

pub proof fn lemma_next_inv<D: Dom>(y: Sys<D>, ds: DState<D>, ds_: DState<D>)
    requires sys_ok::<D>(y), inv::<D>(y, ds), dnext::<D>(y, ds, ds_),
    ensures inv::<D>(y, ds_), forall|j: int| 0 <= j < y.procs.len() ==> keeps::<D>(#[trigger] ds.nodes[j], ds_.nodes[j]),
{
    if exists|i: int, l: Label<D>, out: Seq<Out<D>>| proc_step::<D>(y, ds, ds_, i, l, out) {
        let (i, l, out) = choose|i: int, l: Label<D>, out: Seq<Out<D>>| proc_step::<D>(y, ds, ds_, i, l, out);
        lemma_proc_step::<D>(y, ds, ds_, i, l, out);
    } else {
        let m = choose|m: Msg<D>| faulty_step::<D>(y, ds, ds_, m);
        lemma_faulty_step::<D>(y, ds, ds_, m);
    }
}

// ---------------------------------------------------------------
// Agreement
// ---------------------------------------------------------------

/// Once `2f + 1` precommitted `id` at `r`, no other value has a polka at `r` or later (the paper's Lemma 3 to 5).
proof fn lemma_no_other_polka<D: Dom>(y: Sys<D>, ds: DState<D>, r: int, id: D::Id, r2: int, id2: D::Id)
    requires sys_ok::<D>(y), inv::<D>(y, ds), commits::<D>(y, ds.net, r, id), r <= r2, polka::<D>(y, ds.net, r2, id2),
    ensures id2 == id,
    decreases r2 - r,
{
    let vs = net_votes::<D>(ds.net);
    let pc = voters::<D>(vs, Kind::Precommit, y.height, r, Some(id));
    let pv = voters::<D>(vs, Kind::Prevote, y.height, r2, Some(id2));
    let f = faulty::<D>(y);
    if r2 == r {
        // a correct process precommitted `id` at `r`, so `id` has a polka there too
        let x = lemma_quorum_correct(y.vals, pc, f);
        let a = y.vals[x].0;
        let i = choose|i: int| 0 <= i < y.procs.len() && y.procs[i] == a;
        let v = mkvote::<D>(Kind::Precommit, y.height, r, Some(id), a);
        assert(node_inv::<D>(y, ds.net, a, ds.nodes[i]));
        assert(sent_by::<D>(ds.net, a, v));
        let pv1 = voters::<D>(vs, Kind::Prevote, y.height, r, Some(id));
        assert(quorum(y.vals, pv1));
        // and the two polkas share a correct process, which prevoted once
        let z = lemma_quorums_meet(y.vals, pv, pv1, f);
        let b = y.vals[z].0;
        let j = choose|j: int| 0 <= j < y.procs.len() && y.procs[j] == b;
        assert(node_inv::<D>(y, ds.net, b, ds.nodes[j]));
        let v1 = mkvote::<D>(Kind::Prevote, y.height, r, Some(id), b);
        let v2 = mkvote::<D>(Kind::Prevote, y.height, r, Some(id2), b);
        assert(sent_by::<D>(ds.net, b, v1) && sent_by::<D>(ds.net, b, v2));
    } else {
        // a correct process precommitted `id` at `r` and prevoted `id2` later: the lock rule gives an earlier polka
        let x = lemma_quorums_meet(y.vals, pc, pv, f);
        let a = y.vals[x].0;
        let i = choose|i: int| 0 <= i < y.procs.len() && y.procs[i] == a;
        assert(node_inv::<D>(y, ds.net, a, ds.nodes[i]));
        let v = mkvote::<D>(Kind::Precommit, y.height, r, Some(id), a);
        let w = mkvote::<D>(Kind::Prevote, y.height, r2, Some(id2), a);
        assert(sent_by::<D>(ds.net, a, v) && sent_by::<D>(ds.net, a, w));
        if id2 != id {
            assert(polka_in::<D>(y, ds.net, r, r2, id2));
            let r1 = choose|r1: int| r <= r1 < r2 && #[trigger] polka::<D>(y, ds.net, r1, id2);
            lemma_no_other_polka::<D>(y, ds, r, id, r1, id2);
        }
    }
}

/// `2f + 1` precommits come with a polka at the same round.
proof fn lemma_commit_polka<D: Dom>(y: Sys<D>, ds: DState<D>, r: int, id: D::Id)
    requires sys_ok::<D>(y), inv::<D>(y, ds), commits::<D>(y, ds.net, r, id),
    ensures polka::<D>(y, ds.net, r, id),
{
    let pc = voters::<D>(net_votes::<D>(ds.net), Kind::Precommit, y.height, r, Some(id));
    let x = lemma_quorum_correct(y.vals, pc, faulty::<D>(y));
    let a = y.vals[x].0;
    let i = choose|i: int| 0 <= i < y.procs.len() && y.procs[i] == a;
    assert(node_inv::<D>(y, ds.net, a, ds.nodes[i]));
    assert(sent_by::<D>(ds.net, a, mkvote::<D>(Kind::Precommit, y.height, r, Some(id), a)));
}

/// THE SAFETY THEOREM: in a state that keeps the invariant, no two correct processes have decided different values.
pub proof fn theorem_agreement<D: Dom>(y: Sys<D>, ds: DState<D>)
    requires sys_ok::<D>(y), inv::<D>(y, ds),
    ensures agreement::<D>(ds),
{
    assert forall|i: int, j: int| 0 <= i < ds.nodes.len() && 0 <= j < ds.nodes.len()
        && (#[trigger] ds.nodes[i]).decision is Some && (#[trigger] ds.nodes[j]).decision is Some
        implies D::id(ds.nodes[i].decision->Some_0.value) == D::id(ds.nodes[j].decision->Some_0.value) by {
        assert(node_inv::<D>(y, ds.net, y.procs[i], ds.nodes[i]));
        assert(node_inv::<D>(y, ds.net, y.procs[j], ds.nodes[j]));
        let d = ds.nodes[i].decision->Some_0;
        let e = ds.nodes[j].decision->Some_0;
        lemma_commit_polka::<D>(y, ds, d.round, D::id(d.value));
        lemma_commit_polka::<D>(y, ds, e.round, D::id(e.value));
        if d.round <= e.round {
            lemma_no_other_polka::<D>(y, ds, d.round, D::id(d.value), e.round, D::id(e.value));
        } else {
            lemma_no_other_polka::<D>(y, ds, e.round, D::id(e.value), d.round, D::id(d.value));
        }
    }
}

/// Every state of a behavior keeps the invariant and agreement, and every step keeps each process's history.
pub proof fn theorem_safety<D: Dom>(y: Sys<D>, b: Seq<DState<D>>, k: int)
    requires sys_ok::<D>(y), is_behavior::<D>(y, b), 0 <= k < b.len(),
    ensures
        inv::<D>(y, b[k]),
        agreement::<D>(b[k]),
        k + 1 < b.len() ==> forall|j: int| 0 <= j < y.procs.len() ==> keeps::<D>(#[trigger] b[k].nodes[j], b[k + 1].nodes[j]),
    decreases k,
{
    if k == 0 {
        lemma_init_inv::<D>(y);
    } else {
        theorem_safety::<D>(y, b, k - 1);
        assert(dnext::<D>(y, b[k - 1], b[k - 1 + 1]));
        lemma_next_inv::<D>(y, b[k - 1], b[k]);
    }
    theorem_agreement::<D>(y, b[k]);
    if k + 1 < b.len() { lemma_next_inv::<D>(y, b[k], b[k + 1]); }
}

} // verus!
