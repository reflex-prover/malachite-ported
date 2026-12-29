//! Messages, rounds and voting power.
//!
//! Rounds are integers, as in the paper: the first round is 0, and -1 is "no round" (the paper's initial
//! `lockedRound`, `validRound`, and the `validRound` of a proposal for a fresh value).
use vstd::prelude::*;

verus! {

/// The types one instance of the protocol runs over. The paper's `id(v)` is `id`.
pub trait Dom: Sized {
    type Addr;
    type Height;
    type Value;
    type Id;
    spec fn id(v: Self::Value) -> Self::Id;
}

#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum Kind { Prevote, Precommit }

/// PREVOTE or PRECOMMIT of `from` for a value id, or for nil (`None`).
pub struct Vote<D: Dom> {
    pub kind: Kind,
    pub height: D::Height,
    pub round: int,
    pub id: Option<D::Id>,
    pub from: D::Addr,
}

/// PROPOSAL of `from`; `pol` is the paper's `validRound`: -1 for a fresh value.
pub struct Prop<D: Dom> {
    pub height: D::Height,
    pub round: int,
    pub value: D::Value,
    pub pol: int,
    pub from: D::Addr,
}

/// What validators send each other.
pub enum Msg<D: Dom> {
    Vote(Vote<D>),
    Prop(Prop<D>),
}

impl<D: Dom> Msg<D> {
    pub open spec fn from(self) -> D::Addr {
        match self { Msg::Vote(v) => v.from, Msg::Prop(p) => p.from }
    }
}

/// A value and the round at which it was locked, became valid, or was decided.
pub struct At<D: Dom> {
    pub value: D::Value,
    pub round: int,
}

#[derive(PartialEq, Eq, Structural, Clone, Copy)]
pub enum Clock { Propose, Prevote, Precommit }

/// Everything a process hands out: messages to every validator, and what it tells its own host.
pub enum Out<D: Dom> {
    /// broadcast
    Net(Msg<D>),
    /// "I moved to this round: tell me to start it"
    NewRound(int),
    /// "start this timer for this round"
    Schedule(Clock, int),
    /// L18 `getValue()`: "give me a value to propose in this round"
    GetValue(int),
    /// L51 `decision[h] = v`: the round the process was in, and the proposal it decided
    Decide(int, Prop<D>),
}

// ---------------------------------------------------------------
// Voting power
// ---------------------------------------------------------------

/// The voting power of the validators that satisfy `p`.
pub open spec fn power<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool) -> nat
    decreases vals.len(),
{
    if vals.len() == 0 { 0 } else {
        power(vals.drop_last(), p) + (if p(vals.last().0) { vals.last().1 } else { 0 })
    }
}

/// The voting power of all validators: the paper's n = 3f + 1, weighted.
pub open spec fn total<A>(vals: Seq<(A, nat)>) -> nat { power(vals, |a: A| true) }

/// More than two thirds of the voting power: the paper's 2f + 1.
pub open spec fn quorum<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool) -> bool {
    3 * power(vals, p) > 2 * total(vals)
}

/// More than one third of the voting power: the paper's f + 1.
pub open spec fn one_correct<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool) -> bool {
    3 * power(vals, p) > total(vals)
}

pub proof fn lemma_power_mono<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool)
    requires forall|i: int| 0 <= i < vals.len() && p((#[trigger] vals[i]).0) ==> q(vals[i].0),
    ensures power(vals, p) <= power(vals, q),
    decreases vals.len(),
{
    if vals.len() > 0 {
        let d = vals.drop_last();
        assert forall|i: int| 0 <= i < d.len() && p((#[trigger] d[i]).0) implies q(d[i].0) by { assert(d[i] == vals[i]); }
        lemma_power_mono(d, p, q);
        assert(vals.last() == vals[vals.len() - 1]);
    }
}

pub proof fn lemma_power_ext<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool)
    requires forall|i: int| 0 <= i < vals.len() ==> p((#[trigger] vals[i]).0) == q(vals[i].0),
    ensures power(vals, p) == power(vals, q),
{
    lemma_power_mono(vals, p, q);
    lemma_power_mono(vals, q, p);
}

/// Inclusion and exclusion.
pub proof fn lemma_power_and_or<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool)
    ensures power(vals, p) + power(vals, q) == power(vals, |a: A| p(a) && q(a)) + power(vals, |a: A| p(a) || q(a)),
    decreases vals.len(),
{
    if vals.len() > 0 { lemma_power_and_or(vals.drop_last(), p, q); }
}

/// Two quorums share a validator outside any set of less than one third of the voting power.
pub proof fn lemma_quorums_meet<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, q: spec_fn(A) -> bool, faulty: spec_fn(A) -> bool) -> (i: int)
    requires quorum(vals, p), quorum(vals, q), 3 * power(vals, faulty) < total(vals),
    ensures 0 <= i < vals.len(), p(vals[i].0), q(vals[i].0), !faulty(vals[i].0),
{
    let both = |a: A| p(a) && q(a);
    let either = |a: A| p(a) || q(a);
    lemma_power_and_or(vals, p, q);
    lemma_power_mono(vals, either, |a: A| true);
    if forall|i: int| 0 <= i < vals.len() && both((#[trigger] vals[i]).0) ==> faulty(vals[i].0) {
        lemma_power_mono(vals, both, faulty);
        assert(false);
    }
    let i = choose|i: int| 0 <= i < vals.len() && both((#[trigger] vals[i]).0) && !faulty(vals[i].0);
    i
}

/// A quorum has a validator outside any set of less than one third of the voting power.
pub proof fn lemma_quorum_correct<A>(vals: Seq<(A, nat)>, p: spec_fn(A) -> bool, faulty: spec_fn(A) -> bool) -> (i: int)
    requires quorum(vals, p), 3 * power(vals, faulty) < total(vals),
    ensures 0 <= i < vals.len(), p(vals[i].0), !faulty(vals[i].0),
{
    lemma_quorums_meet(vals, p, p, faulty)
}

} // verus!
