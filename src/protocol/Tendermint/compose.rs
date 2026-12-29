//! The logs of the correct processes and of the faulty validators compose into a behavior of `dist` (the library's
//! `ghost_log_compose`, `ghost_log_run`, `ghost_log_exec`). The last node is the faulty validators, together.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::safety::*;
use super::ghost_log::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, is_mark, sends_between, replay_from, boundaries, lemma_boundaries_basic, lemma_replay_over_marks_from};
use crate::protocol::ghost_log_compose::{ComposeProtocol, node_cert_from, nsegs, seg_lo, seg_hi, seg_sent, seg_trig, seg_label, seg_pre_from,
    seg_post_from, lemma_seg_facts, lemma_boundaries_adjacent, certs_ok, sched_ok, causal, count, ds_at, lemma_ds_at_props, lemma_count_nonneg, lemma_count_scheduled};
use crate::protocol::ghost_log_run::{RunProtocol, lemma_net_kept_from};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;

verus! {

pub type Log<D> = Seq<Entry<Tm<D>>>;

/// The message segment `k` takes from the network.
pub open spec fn consumed_of<D: Dom>(log: Log<D>, k: int) -> Option<Msg<D>> {
    match seg_trig::<Tm<D>>(log, k) { Some(Entry::Recv(_, Out::Net(m))) => Some(m), _ => None }
}

impl<D: Dom> ComposeProtocol for Tm<D> {
    type Cfg = Sys<D>;
    type DState = DState<D>;

    open spec fn n(y: Sys<D>) -> int { y.procs.len() as int + 1 }
    open spec fn cfg_ok(y: Sys<D>) -> bool { sys_ok::<D>(y) }
    open spec fn consts(y: Sys<D>, i: int) -> Who<D> {
        if i < y.procs.len() { Who::Correct(me_of::<D>(y, i)) } else { Who::Faulty(faulty::<D>(y)) }
    }
    open spec fn init_of(y: Sys<D>, i: int) -> Node<D> { init_node::<D>() }
    open spec fn node_of(ds: DState<D>, i: int) -> Node<D> { if i < ds.nodes.len() { ds.nodes[i] } else { init_node::<D>() } }
    open spec fn dinit(y: Sys<D>) -> DState<D> { dinit::<D>(y) }
    open spec fn dstep(y: Sys<D>, ds: DState<D>, i: int, log: Log<D>, k: int) -> DState<D> {
        DState {
            nodes: if i < y.procs.len() { ds.nodes.update(i, seg_post_from::<Tm<D>>(init_node::<D>(), log, k)) } else { ds.nodes },
            net: ds.net.union(net_of::<D>(seg_sent::<Tm<D>>(log, k))),
        }
    }
    open spec fn dnext(y: Sys<D>, ds: DState<D>, ds_: DState<D>) -> bool { dnext::<D>(y, ds, ds_) }
    open spec fn dinv(y: Sys<D>, ds: DState<D>) -> bool { inv::<D>(y, ds) }
    open spec fn admits(y: Sys<D>, ds: DState<D>, i: int, log: Log<D>, k: int) -> bool {
        consumed_of::<D>(log, k) matches Some(m) ==> ds.net.contains(m)
    }

    proof fn lemma_init(y: Sys<D>) { lemma_init_inv::<D>(y); }

    proof fn lemma_step(y: Sys<D>, ds: DState<D>, i: int, log: Log<D>, k: int) {
        let w = Self::consts(y, i);
        lemma_seg_facts::<Tm<D>>(init_node::<D>(), log, w, k);
        let ds_ = Self::dstep(y, ds, i, log, k);
        let out = seg_sent::<Tm<D>>(log, k);
        let s = seg_pre_from::<Tm<D>>(init_node::<D>(), log, k);
        let s_ = seg_post_from::<Tm<D>>(init_node::<D>(), log, k);
        let a = seg_label::<Tm<D>>(log, k);
        assert(act::<D>(w, s, a, s_, out));
        if i < y.procs.len() {
            let l = a->Does_0;
            assert(ds_.nodes[i] == s_);
            assert(ds.nodes[i] == s);
            assert(seg_trig::<Tm<D>>(log, k) == Some(opener::<D>(a)));
            assert(takes::<D>(l) == consumed_of::<D>(log, k));
            assert(ds_.nodes =~= ds.nodes.update(i, ds_.nodes[i]));
            assert(proc_step::<D>(y, ds, ds_, i, l, out));
        } else {
            let m = a->Says_0;
            assert(net_of::<D>(out) =~= iset![m]) by {
                assert(out[0] == Out::<D>::Net(m));
            }
            assert(ds_.net =~= ds.net.insert(m));
            assert(faulty_step::<D>(y, ds, ds_, m));
            // the faulty validators keep no state of the protocol's
            lemma_faulty_stateless::<D>(y, log, k);
        }
        lemma_next_inv::<D>(y, ds, ds_);
    }
}

/// The faulty validators' log never writes a state.
proof fn lemma_faulty_stateless<D: Dom>(y: Sys<D>, log: Log<D>, k: int)
    requires
        node_cert_from::<Tm<D>>(init_node::<D>(), log, Who::Faulty(faulty::<D>(y))),
        0 <= k < nsegs::<Tm<D>>(log),
    ensures
        seg_pre_from::<Tm<D>>(init_node::<D>(), log, k) == init_node::<D>(),
        seg_post_from::<Tm<D>>(init_node::<D>(), log, k) == init_node::<D>(),
    decreases k,
{
    lemma_seg_facts::<Tm<D>>(init_node::<D>(), log, Who::Faulty(faulty::<D>(y)), k);
    if k > 0 {
        lemma_faulty_stateless::<D>(y, log, k - 1);
    } else {
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<Tm<D>>(log);
        assert(log.take(0) =~= Seq::<Entry<Tm<D>>>::empty());
    }
}

impl<D: Dom> RunProtocol for Tm<D> {
    type Pkt = Msg<D>;

    open spec fn consumed(y: Sys<D>, i: int, log: Log<D>, k: int) -> Option<Msg<D>> { consumed_of::<D>(log, k) }
    open spec fn emits(y: Sys<D>, j: int, log: Log<D>, k: int, m: Msg<D>) -> bool { seg_sent::<Tm<D>>(log, k).contains(Out::Net(m)) }
    open spec fn in_net(y: Sys<D>, ds: DState<D>, m: Msg<D>) -> bool { ds.net.contains(m) }
    open spec fn node_scope(y: Sys<D>, i: int, log: Log<D>) -> bool { true }

    proof fn lemma_emits_in_net(y: Sys<D>, ds: DState<D>, j: int, log: Log<D>, k: int, m: Msg<D>) {}
    proof fn lemma_in_net_kept(y: Sys<D>, ds: DState<D>, j: int, log: Log<D>, k: int, m: Msg<D>) {}
    proof fn lemma_admits(y: Sys<D>, ds: DState<D>, i: int, log: Log<D>, k: int) {}
}

// ---------------------------------------------------------------
// Where a behavior of the logs ends
// ---------------------------------------------------------------

/// The log records that `m` was sent.
pub open spec fn said<D: Dom>(log: Log<D>, m: Msg<D>) -> bool {
    exists|t: int| 0 <= t < log.len() && sent_of::<D>()(#[trigger] log[t]) == Some(Out::Net(m))
}

/// What a segment sent, the log records.
proof fn lemma_sent_said<D: Dom>(log: Log<D>, lo: int, hi: int, m: Msg<D>)
    requires 0 <= lo <= hi <= log.len(), sends_between::<Tm<D>>(log, lo, hi).contains(Out::Net(m)),
    ensures said::<D>(log, m),
    decreases hi - lo,
{
    let o = Out::<D>::Net(m);
    if lo < hi {
        let rest = sends_between::<Tm<D>>(log, lo, hi - 1);
        let all = sends_between::<Tm<D>>(log, lo, hi);
        if sent_of::<D>()(log[hi - 1]) != Some(o) {
            let x = choose|x: int| 0 <= x < all.len() && all[x] == o;
            assert(rest[x] == o);
            lemma_sent_said::<D>(log, lo, hi - 1, m);
        }
    }
}

/// The network holds nothing that no log records.
proof fn lemma_net_said<D: Dom>(y: Sys<D>, logs: Seq<Log<D>>, sched: Seq<int>, k: int, m: Msg<D>)
    requires sched_ok::<Tm<D>>(y, logs, sched), 0 <= k <= sched.len(), ds_at::<Tm<D>>(y, logs, sched, k).net.contains(m),
    ensures exists|i: int| 0 <= i <= y.procs.len() && said::<D>(#[trigger] logs[i], m),
    decreases k,
{
    if k > 0 {
        let i = sched[k - 1];
        assert(0 <= sched[k - 1] < Tm::<D>::n(y) && count(sched, sched[k - 1], k - 1) < nsegs::<Tm<D>>(logs[sched[k - 1]]));
        let g = count(sched, i, k - 1);
        lemma_count_nonneg(sched, i, k - 1);
        if ds_at::<Tm<D>>(y, logs, sched, k - 1).net.contains(m) {
            lemma_net_said::<D>(y, logs, sched, k - 1, m);
        } else {
            lemma_boundaries_adjacent::<Tm<D>>(logs[i], g);
            lemma_sent_said::<D>(logs[i], seg_lo::<Tm<D>>(logs[i], g), seg_hi::<Tm<D>>(logs[i], g), m);
        }
    }
}

/// At the end of a schedule that runs every log to its end, every process is where its log ends, and the network holds
/// what the logs record as sent, no more and no less.
pub proof fn lemma_end<D: Dom>(y: Sys<D>, logs: Seq<Log<D>>, sched: Seq<int>)
    requires
        certs_ok::<Tm<D>>(y, logs), sched_ok::<Tm<D>>(y, logs, sched), causal::<Tm<D>>(y, logs, sched),
        forall|i: int| 0 <= i <= y.procs.len() ==> #[trigger] count(sched, i, sched.len() as int) == nsegs::<Tm<D>>(logs[i]),
    ensures ({
        let ds = ds_at::<Tm<D>>(y, logs, sched, sched.len() as int);
        &&& ds.nodes.len() == y.procs.len()
        &&& forall|i: int| 0 <= i < y.procs.len() ==> #[trigger] ds.nodes[i] == replay_from::<Tm<D>>(init_node::<D>(), logs[i])
        &&& forall|m: Msg<D>| #[trigger] ds.net.contains(m) <==> exists|i: int| 0 <= i <= y.procs.len() && said::<D>(#[trigger] logs[i], m)
    }),
{
    let e = sched.len() as int;
    let ds = ds_at::<Tm<D>>(y, logs, sched, e);
    lemma_ds_at_props::<Tm<D>>(y, logs, sched, e);
    assert forall|i: int| 0 <= i < y.procs.len() implies #[trigger] ds.nodes[i] == replay_from::<Tm<D>>(init_node::<D>(), logs[i]) by {
        let l = logs[i];
        assert(node_cert_from::<Tm<D>>(Tm::<D>::init_of(y, i), l, Tm::<D>::consts(y, i)));
        assert(Tm::<D>::node_of(ds, i) == ds.nodes[i]);
        assert(count(sched, i, e) == nsegs::<Tm<D>>(l));
        lemma_boundaries_basic::<Tm<D>>(l);
        let b = seg_lo::<Tm<D>>(l, nsegs::<Tm<D>>(l));
        assert(b == boundaries::<Tm<D>>(l).last());
        lemma_replay_over_marks_from::<Tm<D>>(init_node::<D>(), l, b, l.len() as int);
        assert(l.take(l.len() as int) =~= l);
    }
    assert forall|m: Msg<D>| #[trigger] ds.net.contains(m) <==> exists|i: int| 0 <= i <= y.procs.len() && said::<D>(#[trigger] logs[i], m) by {
        if ds.net.contains(m) { lemma_net_said::<D>(y, logs, sched, e, m); }
        if exists|i: int| 0 <= i <= y.procs.len() && said::<D>(#[trigger] logs[i], m) {
            let i = choose|i: int| 0 <= i <= y.procs.len() && said::<D>(#[trigger] logs[i], m);
            let l = logs[i];
            let t = choose|t: int| 0 <= t < l.len() && sent_of::<D>()(#[trigger] l[t]) == Some(Out::Net(m));
            assert(node_cert_from::<Tm<D>>(Tm::<D>::init_of(y, i), l, Tm::<D>::consts(y, i)));
            let k = gx::lemma_seg_containing::<Tm<D>>(l, t);
            lemma_boundaries_adjacent::<Tm<D>>(l, k);
            gx::lemma_send_between::<Tm<D>>(l, seg_lo::<Tm<D>>(l, k), seg_hi::<Tm<D>>(l, k), t);
            lemma_count_scheduled(sched, i, e, k);
            let x = choose|x: int| 0 <= x < e && #[trigger] sched[x] == i && count(sched, i, x) == k;
            assert(ds_at::<Tm<D>>(y, logs, sched, x + 1).net.contains(m));
            lemma_net_kept_from::<Tm<D>>(y, logs, sched, m, x + 1, e);
        }
    }
}

// ---------------------------------------------------------------
// The wire
// ---------------------------------------------------------------

/// A message on its way to one node: a broadcast is one of these for every node.
pub struct Wire<D: Dom> {
    pub to: int,
    pub msg: Msg<D>,
}

pub struct TmWire;

impl<D: Dom> ExecBridge<Tm<D>> for TmWire {
    type Wire = Wire<D>;

    open spec fn reads(&self, y: Sys<D>, i: int, e: Entry<Tm<D>>, w: Wire<D>) -> bool {
        recv_of::<D>()(e) == Some(w.msg)
    }
    open spec fn recorded(&self, y: Sys<D>, j: int, l: Log<D>, w: Wire<D>) -> bool {
        said::<D>(l, w.msg)
    }
    open spec fn dst(&self, y: Sys<D>, w: Wire<D>) -> int { w.to }
    open spec fn is_rcv(&self, e: Entry<Tm<D>>) -> bool { recv_of::<D>()(e) is Some }
    open spec fn rcv_pos(&self, y: Sys<D>, log: Log<D>, k: int) -> int { gx::trig_pos::<Tm<D>>(log, k) }
    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, y: Sys<D>, i: int, log: Log<D>, k: int) {
        lemma_boundaries_adjacent::<Tm<D>>(log, k);
        gx::lemma_opener_pos::<Tm<D>>(log, seg_hi::<Tm<D>>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, y: Sys<D>, i: int, li: Log<D>, k: int, j: int, lj: Log<D>, h: int, w: Wire<D>) {
        lemma_boundaries_adjacent::<Tm<D>>(li, k);
        gx::lemma_opener_pos::<Tm<D>>(li, seg_hi::<Tm<D>>(li, k) - 1);
        assert(consumed_of::<D>(li, k) == Some(w.msg));
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && sent_of::<D>()(#[trigger] lh[t]) == Some(Out::Net(w.msg));
        assert(lj[t] == lh[t]);
        let k1 = gx::lemma_seg_containing::<Tm<D>>(lj, t);
        lemma_boundaries_adjacent::<Tm<D>>(lj, k1);
        gx::lemma_send_between::<Tm<D>>(lj, seg_lo::<Tm<D>>(lj, k1), seg_hi::<Tm<D>>(lj, k1), t);
        assert(Tm::<D>::emits(y, j, lj, k1, Tm::<D>::consumed(y, i, li, k)->Some_0));
        assert(0 <= k1 < nsegs::<Tm<D>>(lj) && seg_lo::<Tm<D>>(lj, k1) <= t < seg_hi::<Tm<D>>(lj, k1) && t < h
            && !is_mark::<Tm<D>>(lj[t]) && Tm::<D>::emits(y, j, lj, k1, Tm::<D>::consumed(y, i, li, k)->Some_0));
    }
}

} // verus!
