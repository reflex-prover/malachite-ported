//! A value and the weight of votes for it.
use vstd::prelude::*;
use super::super::types::*;
use super::super::map::*;
use super::tally::*;

verus! {

/// A value and the weight of votes for it.
pub struct ValuesWeights<V> {
    pub value_weights: VecMap<V, VotingPower>,
}

impl<V: Leaf> ValuesWeights<V> {
    pub open spec fn wf(&self) -> bool { self.value_weights.wf() }

    /// The weight behind a value: 0 for one it has no entry for.
    pub open spec fn wt(&self, v: V) -> nat {
        match self.value_weights.spec_get(v) { Some(w) => w as nat, None => 0 }
    }

    // [port, T5]
    pub fn new() -> (r: Self)
        ensures r.wf(), r.value_weights.entries@.len() == 0, forall|v: V| #[trigger] r.wt(v) == 0,
    { ValuesWeights { value_weights: VecMap::new() } }

    /// Add weight to the value and return the new weight.
    // [port, T1, T8, T11]
    pub fn add(&mut self, value: V, weight: VotingPower) -> (r: VotingPower)
        requires old(self).wf(), old(self).wt(value) + weight <= u64::MAX,
        ensures
            self.wf(), r == self.wt(value),
            forall|v: V| #[trigger] self.wt(v) == old(self).wt(v) + (if v == value { weight as nat } else { 0 }),
    {
        // [port, T6] upstream: `entry(value).or_insert(0)`, then `checked_add(weight).expect(..)`
        let old_weight = match self.value_weights.get(&value) { Some(w) => *w, None => 0 };
        let entry = old_weight.checked_add(weight).unwrap();
        self.value_weights.insert(value, entry);
        entry
    }

    /// Subtract weight from the value and return the remaining weight, removing the entry once it reaches zero.
    // [port, T1, T6, T8, T9, T11]
    pub fn sub(&mut self, value: &V, weight: VotingPower) -> (r: VotingPower)
        requires old(self).wf(), old(self).value_weights.spec_get(*value) is Some ==> weight <= old(self).wt(*value),
        ensures
            self.wf(), r == self.wt(*value),
            forall|v: V| #[trigger] self.wt(v) == (if v == *value && old(self).wt(v) > 0 { (old(self).wt(v) - weight) as nat } else { old(self).wt(v) }),
    {
        let entry = match self.value_weights.get(value) {
            // [port, T7] upstream's `debug_assert!(false)` is not in a release build
            None => { return 0; },
            Some(e) => *e,
        };
        let remaining = entry.checked_sub(weight).unwrap();
        if remaining == 0 {
            self.value_weights.remove(value);
        } else {
            self.value_weights.insert(value.clone(), remaining);
        }
        remaining
    }

    /// Return the weight of the value, or 0 if it is not present.
    // [port, T1, T8]
    pub fn get(&self, value: &V) -> (r: VotingPower)
        requires self.wf(),
        ensures r == self.wt(*value),
    { match self.value_weights.get(value) { Some(w) => *w, None => 0 } }

    /// Return the sum of the weights of all values.
    // [port, T5, T8, T9, T11]
    pub fn sum(&self) -> (r: VotingPower)
        requires weight_sum(self.value_weights.entries@) <= u64::MAX,
        ensures r == weight_sum(self.value_weights.entries@),
    {
        let e = &self.value_weights.entries;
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
            weight = weight.checked_add(e[i].1).unwrap();
            i += 1;
        }
        assert(e@.take(i as int) =~= e@);
        weight
    }
}

pub proof fn lemma_weight_sum_take<K>(e: Seq<(K, u64)>, n: int)
    requires 0 <= n <= e.len(),
    ensures weight_sum(e.take(n)) <= weight_sum(e),
    decreases e.len(),
{
    if n < e.len() {
        lemma_weight_sum_take(e.drop_last(), n);
        assert(e.drop_last().take(n) =~= e.take(n));
    } else {
        assert(e.take(n) =~= e);
    }
}

} // verus!
