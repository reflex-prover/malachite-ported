//! For tracking the weight (ie. voting power) of each validator.
use vstd::prelude::*;
use super::super::types::*;
use super::super::map::*;
use super::tally::*;
use super::value_weights::lemma_weight_sum_take;
use crate::protocol::Tendermint::types::{power, total, lemma_power_ext, lemma_power_mono};

verus! {

/// Keeps track of the weight (ie. voting power) of each validator.
pub struct RoundWeights<A> {
    pub map: VecMap<A, VotingPower>,
}

/// The map holds the voting power of the validators with a stored vote.
pub open spec fn weights_ok<Ctx: Context>(w: RoundWeights<Ctx::Address>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>) -> bool {
    &&& w.map.wf()
    &&& forall|a: Ctx::Address| (#[trigger] w.map.spec_get(a)) is Some <==> seen::<Ctx>(kv)(a)
    &&& forall|a: Ctx::Address| (#[trigger] w.map.spec_get(a)) matches Some(x) ==> weighs(vals, a, x as nat)
}

impl<A: Leaf> RoundWeights<A> {
    // [port, T5]
    pub fn new() -> (r: Self)
        ensures r.map.wf(), forall|a: A| (#[trigger] r.map.spec_get(a)) is None,
    { RoundWeights { map: VecMap::new() } }

    /// Set the weight of the given address, if it is not already set.
    // [port, T1, T5, T9]
    pub fn set_once(&mut self, address: &A, weight: VotingPower)
        requires old(self).map.wf(),
        ensures self.map.wf(), forall|a: A| #[trigger] self.map.spec_get(a) ==
            (if a == *address && old(self).map.spec_get(a) is None { Some(weight) } else { old(self).map.spec_get(a) }),
    {
        if self.map.get(address).is_none() {
            self.map.insert(address.clone(), weight);
        }
    }

    /// Return the weight of the given address, or 0 if it is not set.
    // [port, T1, T8, T9]
    pub fn get(&self, address: &A) -> (r: VotingPower)
        requires self.map.wf(),
        ensures r == (match self.map.spec_get(*address) { Some(w) => w, None => 0 }),
    { match self.map.get(address) { Some(w) => *w, None => 0 } }

    /// Return the sum of all weights.
    // [port, T5, T8]
    pub fn sum(&self) -> (r: VotingPower)
        requires weight_sum(self.map.entries@) <= u64::MAX,
        ensures r == weight_sum(self.map.entries@),
    {
        let e = &self.map.entries;
        let mut weight: VotingPower = 0;
        let mut i: usize = 0;
        while i < e.len()
            invariant 0 <= i <= e@.len(), weight == weight_sum(e@.take(i as int)), weight_sum(e@) <= u64::MAX,
            decreases e@.len() - i,
        {
            proof {
                assert(e@.take(i + 1).drop_last() =~= e@.take(i as int));
                lemma_weight_sum_take(e@, i + 1);
            }
            weight = weight + e[i].1;
            i += 1;
        }
        assert(e@.take(i as int) =~= e@);
        weight
    }
}

/// The sum is the exact voting power of the validators with a stored vote.
pub proof fn lemma_weights_sum<Ctx: Context>(w: RoundWeights<Ctx::Address>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>)
    requires weights_ok::<Ctx>(w, vals, kv), distinct(vals), total(vals) <= u64::MAX,
    ensures weight_sum(w.map.entries@) == power(vals, seen::<Ctx>(kv)), power(vals, seen::<Ctx>(kv)) <= u64::MAX,
{
    let e = w.map.entries@;
    let f = |a: Ctx::Address| (|x: Ctx::Address| x == a);
    let none = |x: Ctx::Address| false;
    lemma_power_le(vals, seen::<Ctx>(kv));
    assert forall|i: int| 0 <= i < e.len() implies (#[trigger] e[i]).1 == power(vals, f(e[i].0)) by {
        lemma_at(e, i);
        assert(w.map.spec_get(e[i].0) == Some(e[i].1));
        lemma_power_none(vals, none);
        lemma_power_insert(vals, none, f(e[i].0), e[i].0, e[i].1 as nat);
    }
    assert forall|i: int, j: int, a: Ctx::Address| #![trigger f(e[i].0)(a), f(e[j].0)(a)] 0 <= i < j < e.len() implies !(f(e[i].0)(a) && f(e[j].0)(a)) by {
        assert(e[i].0 != e[j].0);
    }
    lemma_weight_sum(vals, e, f);
    let all = |a: Ctx::Address| exists|i: int| 0 <= i < e.len() && #[trigger] f(e[i].0)(a);
    assert forall|x: int| 0 <= x < vals.len() implies all((#[trigger] vals[x]).0) == seen::<Ctx>(kv)(vals[x].0) by {
        let a = vals[x].0;
        lemma_find(e, a);
        if all(a) {
            let i = choose|i: int| 0 <= i < e.len() && #[trigger] f(e[i].0)(a);
            lemma_at(e, i);
            assert(w.map.spec_get(a) is Some);
        }
        if seen::<Ctx>(kv)(a) {
            assert(w.map.spec_get(a) is Some);
            let i = find(e, a);
            assert(f(e[i].0)(a));
        }
    }
    lemma_power_ext(vals, all, seen::<Ctx>(kv));
}

} // verus!
