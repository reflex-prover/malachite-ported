//! A process's ghost log: one closed segment per rule it follows. The segment records the message the rule takes (the
//! opener), the process's new state, and everything the rule hands out, in order.
//!
//! The Byzantine validators share one log of their own (`Who::Faulty`): each segment is one message in one of their
//! names. It is a contract, not code: nothing about a faulty validator is verified.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, replay_from, fully_closed, is_opener, log_grows, sends_between};
use crate::protocol::ghost_log_local::{LocalInv, seg_state_from, seg_sends, seg_trigger, lemma_seg_open_from, lemma_seg_set_from, lemma_seg_send_from};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_handle::{GLog, apply_all, pre_if, lemma_after_pre};
use crate::protocol::ghost_log_compose::node_cert_from;
use crate::protocol::ghost_log_exec::picks;

verus! {

pub struct Tm<D: Dom> { d: core::marker::PhantomData<D> }

pub enum Field { Node }

#[verifier::reject_recursive_types(D)]
pub enum Who<D: Dom> {
    Correct(Me<D>),
    /// Whoever this holds for may be spoken for.
    Faulty(spec_fn(D::Addr) -> bool),
}

pub enum Act<D: Dom> {
    Does(Label<D>),
    Says(Msg<D>),
}

/// One step of whoever keeps the log.
pub open spec fn act<D: Dom>(w: Who<D>, s: Node<D>, l: Act<D>, s_: Node<D>, out: Seq<Out<D>>) -> bool {
    match (w, l) {
        (Who::Correct(c), Act::Does(l)) => rule::<D>(c, s, l, s_, out),
        (Who::Faulty(f), Act::Says(m)) => f(m.from()) && s_ == s && out == seq![Out::Net(m)],
        _ => false,
    }
}

impl<D: Dom> LogProtocol for Tm<D> {
    type State = Node<D>;
    type Field = Field;
    type Value = Node<D>;
    type Label = Act<D>;
    type Msg = Out<D>;
    type Consts = Who<D>;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    open spec fn init() -> Node<D> { init_node::<D>() }
    open spec fn apply(s: Node<D>, f: Field, v: Node<D>) -> Node<D> { v }
    open spec fn enabled(s: Node<D>, e: Entry<Tm<D>>) -> bool { true }
    open spec fn action_holds(label: Act<D>, s: Node<D>, s_: Node<D>, c: Who<D>, sent: Seq<Out<D>>) -> bool {
        act::<D>(c, s, label, s_, sent)
    }
    open spec fn init_ok(s: Node<D>, c: Who<D>) -> bool { s == init_node::<D>() }
    open spec fn next(s: Node<D>, s_: Node<D>, c: Who<D>) -> bool {
        exists|l: Act<D>, out: Seq<Out<D>>| act::<D>(c, s, l, s_, out)
    }
    proof fn lemma_init_ok(c: Who<D>) {}
    proof fn lemma_action_next(label: Act<D>, s: Node<D>, s_: Node<D>, c: Who<D>, sent: Seq<Out<D>>) {}
}

/// What opens a rule's segment: the message it takes, or nothing.
pub open spec fn opener<D: Dom>(l: Act<D>) -> Entry<Tm<D>> {
    match l {
        Act::Does(Label::ReceiveVote(v)) => Entry::Recv(0, Out::Net(Msg::Vote(v))),
        Act::Does(Label::ReceiveProp(p, _)) => Entry::Recv(0, Out::Net(Msg::Prop(p))),
        _ => Entry::Tick,
    }
}

impl<D: Dom> LocalInv for Tm<D> {
    open spec fn label_compatible(label: Act<D>, trigger: Option<Entry<Tm<D>>>) -> bool { trigger == Some(opener::<D>(label)) }
    /// A message goes to every validator, and the rest to the process's own host: a `Send`'s destination says nothing.
    open spec fn dst_ok(label: Act<D>, trigger: Option<Entry<Tm<D>>>, dst: int) -> bool { true }
}

// ---------------------------------------------------------------
// Reading a log
// ---------------------------------------------------------------

/// The process's state after its log.
pub open spec fn state_of<D: Dom>(g: GLog<Tm<D>>) -> Node<D> { replay_from::<Tm<D>>(g.start(), g@) }

pub open spec fn sent_of<D: Dom>() -> spec_fn(Entry<Tm<D>>) -> Option<Out<D>> {
    |e: Entry<Tm<D>>| match e { Entry::Send(_, m) => Some(m), _ => None }
}

pub open spec fn recv_of<D: Dom>() -> spec_fn(Entry<Tm<D>>) -> Option<Msg<D>> {
    |e: Entry<Tm<D>>| match e { Entry::Recv(_, Out::Net(m)) => Some(m), _ => None }
}

pub open spec fn rule_done<D: Dom>() -> spec_fn(Entry<Tm<D>>) -> Option<Label<D>> {
    |e: Entry<Tm<D>>| match e { Entry::Close(Act::Does(l)) => Some(l), _ => None }
}

/// The rules the log records as followed, in order.
pub open spec fn rules<D: Dom>(l: Seq<Entry<Tm<D>>>) -> Seq<Label<D>> { picks(l, rule_done::<D>()) }

/// Everything the log records as handed out, in order.
pub open spec fn outs<D: Dom>(l: Seq<Entry<Tm<D>>>) -> Seq<Out<D>> { picks(l, sent_of::<D>()) }

/// Every message the log records as received, in order.
pub open spec fn ins<D: Dom>(l: Seq<Entry<Tm<D>>>) -> Seq<Msg<D>> { picks(l, recv_of::<D>()) }

/// The message a rule takes, as a sequence.
pub open spec fn taken<D: Dom>(l: Label<D>) -> Seq<Msg<D>> {
    match super::dist::takes::<D>(l) { Some(m) => seq![m], None => Seq::empty() }
}

/// `l` is a legal log of `w`'s, every segment closed.
#[verifier::opaque]
pub open spec fn certified<D: Dom>(l: Seq<Entry<Tm<D>>>, w: Who<D>) -> bool { node_cert_from::<Tm<D>>(init_node::<D>(), l, w) }

/// The log of whoever `w` is, between two segments.
pub open spec fn between<D: Dom>(g: GLog<Tm<D>>, w: Who<D>) -> bool {
    &&& g.consts() == w
    &&& g.start() == init_node::<D>()
    &&& fully_closed::<Tm<D>>(g@)
    &&& certified::<D>(g@, w)
}

/// The log of correct process `c`, between two rules.
pub open spec fn log_ok<D: Dom>(g: GLog<Tm<D>>, c: Me<D>) -> bool { between::<D>(g, Who::Correct(c)) }

proof fn lemma_picks_push<D: Dom, W>(l: Seq<Entry<Tm<D>>>, e: Entry<Tm<D>>, f: spec_fn(Entry<Tm<D>>) -> Option<W>)
    ensures picks(l.push(e), f) == (match f(e) { Some(w) => picks(l, f).push(w), None => picks(l, f) }),
{
    assert(l.push(e).drop_last() =~= l);
}

/// What the handle guarantees of a closed log.
proof fn lemma_certified<D: Dom>(tracked g: &GLog<Tm<D>>, w: Who<D>)
    requires g.consts() == w, g.start() == init_node::<D>(), fully_closed::<Tm<D>>(g@),
    ensures between::<D>(*g, w),
{
    g.lemma_ok();
    reveal(certified);
}

/// A fresh log.
proof fn blank<D: Dom>(w: Who<D>) -> (tracked g: GLog<Tm<D>>)
    ensures between::<D>(g, w), g@ == Seq::<Entry<Tm<D>>>::empty(),
{
    let tracked g = GLog::<Tm<D>>::new(w);
    GLog::<Tm<D>>::lemma_spec_of(Seq::<Entry<Tm<D>>>::empty(), w);
    lemma_certified::<D>(&g, w);
    g
}

/// A fresh process's log.
pub proof fn new_log<D: Dom>(c: Me<D>) -> (tracked g: GLog<Tm<D>>)
    ensures log_ok::<D>(g, c), state_of::<D>(g) == init_node::<D>(), g@ == Seq::<Entry<Tm<D>>>::empty(),
        outs::<D>(g@) == Seq::<Out<D>>::empty(), ins::<D>(g@) == Seq::<Msg<D>>::empty(), rules::<D>(g@) == Seq::<Label<D>>::empty(),
{
    blank::<D>(Who::Correct(c))
}

/// Records what the open segment still has to hand out.
proof fn send_rest<D: Dom>(tracked g: &mut GLog<Tm<D>>, sends: Seq<Out<D>>, k: int)
    requires
        old(g).perm() is Some, old(g).perm()->Some_0.sends == sends,
        0 <= k <= sends.len(),
        seg_sends::<Tm<D>>(old(g)@) == sends.take(k),
    ensures
        g.perm() == old(g).perm(), g.owed() == old(g).owed(), g.consts() == old(g).consts(), g.start() == old(g).start(),
        seg_sends::<Tm<D>>(g@) == sends,
        old(g)@.is_prefix_of(g@),
        state_of::<D>(*g) == state_of::<D>(*old(g)),
        outs::<D>(g@) == outs::<D>(old(g)@) + sends.skip(k),
        ins::<D>(g@) == ins::<D>(old(g)@),
        rules::<D>(g@) == rules::<D>(old(g)@),
    decreases sends.len() - k,
{
    let l0 = g@;
    if k < sends.len() {
        let m = sends[k];
        assert(sends.take(k + 1) =~= sends.take(k).push(m));
        g.lemma_ok();
        lemma_seg_send_from::<Tm<D>>(g.start(), l0, 0, m, g.consts());
        g.send(0, m);
        lemma_picks_push::<D, Out<D>>(l0, Entry::Send(0, m), sent_of::<D>());
        lemma_picks_push::<D, Msg<D>>(l0, Entry::Send(0, m), recv_of::<D>());
        lemma_picks_push::<D, Label<D>>(l0, Entry::Send(0, m), rule_done::<D>());
        send_rest::<D>(g, sends, k + 1);
        assert(outs::<D>(l0) + sends.skip(k) =~= outs::<D>(l0).push(m) + sends.skip(k + 1));
    } else {
        assert(sends.take(k) =~= sends);
        assert(outs::<D>(l0) + sends.skip(k) =~= outs::<D>(l0));
    }
}

/// The message a segment takes, and the rule it is, as sequences.
spec fn act_takes<D: Dom>(a: Act<D>) -> Seq<Msg<D>> { match a { Act::Does(l) => taken::<D>(l), Act::Says(_) => Seq::empty() } }
spec fn act_rule<D: Dom>(a: Act<D>) -> Seq<Label<D>> { match a { Act::Does(l) => seq![l], Act::Says(_) => Seq::empty() } }

/// Records one step as one closed segment. The step is shown legal before anything of it is recorded.
proof fn write<D: Dom>(tracked g: &mut GLog<Tm<D>>, w: Who<D>, a: Act<D>, post: Node<D>, out: Seq<Out<D>>)
    requires
        between::<D>(*old(g), w),
        act::<D>(w, state_of::<D>(*old(g)), a, post, out),
    ensures
        between::<D>(*g, w),
        state_of::<D>(*g) == post,
        old(g)@.is_prefix_of(g@),
        outs::<D>(g@) == outs::<D>(old(g)@) + out,
        ins::<D>(g@) == ins::<D>(old(g)@) + act_takes::<D>(a),
        rules::<D>(g@) == rules::<D>(old(g)@) + act_rule::<D>(a),
{
    let l0 = g@;
    let s0 = g.start();
    let e = opener::<D>(a);
    let perm = Perm::<Tm<D>> { label: a, post, sends: out };
    let nowr = Seq::<(Field, Node<D>)>::empty();
    let wrs = pre_if::<Tm<D>>(true, Field::Node, post, nowr);
    lemma_after_pre::<Tm<D>>(state_of::<D>(*g), true, Field::Node, post, nowr);
    assert(apply_all::<Tm<D>>(post, nowr) == post) by { reveal_with_fuel(apply_all, 1); }
    assert(wrs.drop_first() =~= nowr);
    g.lemma_ok();
    lemma_seg_open_from::<Tm<D>>(s0, l0, e, w);
    g.open_with(e, perm, wrs);
    let l1 = g@;
    lemma_picks_push::<D, Out<D>>(l0, e, sent_of::<D>());
    lemma_picks_push::<D, Msg<D>>(l0, e, recv_of::<D>());
    lemma_picks_push::<D, Label<D>>(l0, e, rule_done::<D>());
    g.lemma_ok();
    lemma_seg_set_from::<Tm<D>>(s0, l1, Field::Node, post, w);
    g.set_next(Field::Node, post);
    let l2 = g@;
    lemma_picks_push::<D, Out<D>>(l1, Entry::Set(Field::Node, post), sent_of::<D>());
    lemma_picks_push::<D, Msg<D>>(l1, Entry::Set(Field::Node, post), recv_of::<D>());
    lemma_picks_push::<D, Label<D>>(l1, Entry::Set(Field::Node, post), rule_done::<D>());
    assert(out.take(0) =~= Seq::<Out<D>>::empty());
    send_rest::<D>(g, out, 0);
    assert(out.skip(0) =~= out);
    let l3 = g@;
    g.lemma_ok();
    crate::protocol::ghost_log_local::lemma_seg_close_from::<Tm<D>>(s0, l3, a, w);
    g.close_done();
    lemma_certified::<D>(g, w);
    lemma_picks_push::<D, Out<D>>(l3, Entry::Close(a), sent_of::<D>());
    lemma_picks_push::<D, Msg<D>>(l3, Entry::Close(a), recv_of::<D>());
    lemma_picks_push::<D, Label<D>>(l3, Entry::Close(a), rule_done::<D>());
    assert(l0.is_prefix_of(l2));
    assert(ins::<D>(l0) + act_takes::<D>(a) =~= ins::<D>(g@));
    assert(outs::<D>(l0) + out =~= outs::<D>(g@));
    assert(rules::<D>(l0) + act_rule::<D>(a) =~= rules::<D>(g@));
}

/// Records one rule of a correct process.
pub proof fn record<D: Dom>(tracked g: &mut GLog<Tm<D>>, c: Me<D>, l: Label<D>, post: Node<D>, out: Seq<Out<D>>)
    requires
        log_ok::<D>(*old(g), c),
        rule::<D>(c, state_of::<D>(*old(g)), l, post, out),
    ensures
        log_ok::<D>(*g, c),
        state_of::<D>(*g) == post,
        old(g)@.is_prefix_of(g@),
        outs::<D>(g@) == outs::<D>(old(g)@) + out,
        ins::<D>(g@) == ins::<D>(old(g)@) + taken::<D>(l),
        rules::<D>(g@) == rules::<D>(old(g)@).push(l),
{
    let r0 = rules::<D>(g@);
    write::<D>(g, Who::Correct(c), Act::Does(l), post, out);
    assert(r0 + seq![l] =~= r0.push(l));
}

/// The log of the validators `f` holds for, after they said `ms`.
pub proof fn speak<D: Dom>(f: spec_fn(D::Addr) -> bool, ms: Seq<Msg<D>>) -> (tracked g: GLog<Tm<D>>)
    requires forall|k: int| 0 <= k < ms.len() ==> f((#[trigger] ms[k]).from()),
    ensures between::<D>(g, Who::Faulty(f)), outs::<D>(g@) == ms.map_values(|m: Msg<D>| Out::Net(m)), ins::<D>(g@) == Seq::<Msg<D>>::empty(),
    decreases ms.len(),
{
    let h = |m: Msg<D>| Out::Net(m);
    if ms.len() == 0 {
        let tracked g = blank::<D>(Who::Faulty(f));
        assert(ms.map_values(h) =~= Seq::empty());
        g
    } else {
        let d = ms.drop_last();
        assert forall|k: int| 0 <= k < d.len() implies f((#[trigger] d[k]).from()) by { assert(d[k] == ms[k]); }
        let tracked mut g = speak::<D>(f, d);
        let m = ms.last();
        assert(m == ms[ms.len() - 1]);
        let s = state_of::<D>(g);
        write::<D>(&mut g, Who::Faulty(f), Act::Says(m), s, seq![Out::Net(m)]);
        assert(d.map_values(h) + seq![Out::Net(m)] =~= ms.map_values(h));
        assert(ins::<D>(g@) =~= Seq::empty());
        g
    }
}

} // verus!
