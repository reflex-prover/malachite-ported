//! The distributed system at one height: the correct processes, each running `node::rule`, a network that keeps
//! every message ever sent, and Byzantine validators, who may send anything in their own name at any time.
use vstd::prelude::*;
use super::types::*;
use super::node::*;

verus! {

/// The system: the validators, the proposer of each round, and which validators are correct processes.
#[verifier::reject_recursive_types(D)]
pub struct Sys<D: Dom> {
    pub height: D::Height,
    pub vals: Seq<(D::Addr, nat)>,
    pub proposer: spec_fn(int) -> D::Addr,
    /// The addresses of the correct processes.
    pub procs: Seq<D::Addr>,
}

/// Anybody who is not one of the correct processes.
pub open spec fn faulty<D: Dom>(y: Sys<D>) -> spec_fn(D::Addr) -> bool {
    |a: D::Addr| !y.procs.contains(a)
}

/// The paper's fault bound, n > 3f, in voting power; and no address names two processes.
pub open spec fn sys_ok<D: Dom>(y: Sys<D>) -> bool {
    &&& 3 * power(y.vals, faulty::<D>(y)) < total(y.vals)
    &&& forall|i: int, j: int| 0 <= i < j < y.procs.len() ==> y.procs[i] != y.procs[j]
}

pub open spec fn me_of<D: Dom>(y: Sys<D>, i: int) -> Me<D> {
    Me { addr: y.procs[i], height: y.height, vals: y.vals, proposer: y.proposer }
}

#[verifier::reject_recursive_types(D)]
pub struct DState<D: Dom> {
    pub nodes: Seq<Node<D>>,
    /// Every message sent so far.
    pub net: ISet<Msg<D>>,
}

pub open spec fn dinit<D: Dom>(y: Sys<D>) -> DState<D> {
    DState { nodes: Seq::new(y.procs.len(), |i: int| init_node::<D>()), net: ISet::empty() }
}

/// The messages among what a process hands out.
pub open spec fn net_of<D: Dom>(out: Seq<Out<D>>) -> ISet<Msg<D>> {
    ISet::new(|m: Msg<D>| out.contains(Out::Net(m)))
}

/// The message a rule takes from the network.
pub open spec fn takes<D: Dom>(l: Label<D>) -> Option<Msg<D>> {
    match l {
        Label::ReceiveVote(v) => Some(Msg::Vote(v)),
        Label::ReceiveProp(p, _) => Some(Msg::Prop(p)),
        _ => None,
    }
}

/// Process `i` follows the rule `l`.
pub open spec fn proc_step<D: Dom>(y: Sys<D>, ds: DState<D>, ds_: DState<D>, i: int, l: Label<D>, out: Seq<Out<D>>) -> bool {
    &&& 0 <= i < y.procs.len()
    &&& rule::<D>(me_of::<D>(y, i), ds.nodes[i], l, ds_.nodes[i], out)
    &&& takes::<D>(l) matches Some(m) ==> ds.net.contains(m)
    &&& ds_ == (DState { nodes: ds.nodes.update(i, ds_.nodes[i]), net: ds.net.union(net_of::<D>(out)) })
}

/// A Byzantine validator sends `m`.
pub open spec fn faulty_step<D: Dom>(y: Sys<D>, ds: DState<D>, ds_: DState<D>, m: Msg<D>) -> bool {
    &&& faulty::<D>(y)(m.from())
    &&& ds_ == (DState { net: ds.net.insert(m), ..ds })
}

pub open spec fn dnext<D: Dom>(y: Sys<D>, ds: DState<D>, ds_: DState<D>) -> bool {
    ||| exists|i: int, l: Label<D>, out: Seq<Out<D>>| proc_step::<D>(y, ds, ds_, i, l, out)
    ||| exists|m: Msg<D>| faulty_step::<D>(y, ds, ds_, m)
}

/// A behavior: from the initial state, step by step.
pub open spec fn is_behavior<D: Dom>(y: Sys<D>, b: Seq<DState<D>>) -> bool {
    &&& b.len() > 0
    &&& b[0] == dinit::<D>(y)
    &&& forall|k: int| 0 <= k < b.len() - 1 ==> dnext::<D>(y, #[trigger] b[k], b[k + 1])
}

} // verus!
