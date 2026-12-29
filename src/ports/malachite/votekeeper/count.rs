//! For tallying votes of the same type.
use vstd::prelude::*;
use super::super::types::*;
use super::super::map::*;
use super::tally::*;
use super::value_weights::*;
use crate::protocol::Tendermint::types::{power, total, lemma_power_ext, lemma_power_mono};

verus! {

/// VoteCount tallys votes of the same type.
/// Votes are for nil or for some value.
pub struct VoteCount<Ctx: Context> {
    /// Weight of votes for the values, including nil
    pub values_weights: ValuesWeights<NilOrVal<ValueId<Ctx>>>,
    /// Addresses of validators who voted for the values
    pub validator_addresses: VecSet<Ctx::Address>,
}

/// The count is that of the stored votes of type `k`.
pub open spec fn count_ok<Ctx: Context>(c: VoteCount<Ctx>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, k: VoteType) -> bool {
    &&& c.values_weights.wf()
    &&& forall|id: NilOrVal<ValueId<Ctx>>| #[trigger] c.values_weights.wt(id) == tally::<Ctx>(vals, kv, k, id)
    &&& forall|a: Ctx::Address| #[trigger] c.validator_addresses.has(a) == voted::<Ctx>(kv, k)(a)
}

/// The weights add up to the exact voting power of everybody who voted.
pub proof fn lemma_count_sum<Ctx: Context>(c: VoteCount<Ctx>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, k: VoteType)
    requires count_ok::<Ctx>(c, vals, kv, k), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
    ensures weight_sum(c.values_weights.value_weights.entries@) == tally_any::<Ctx>(vals, kv, k), tally_any::<Ctx>(vals, kv, k) <= u64::MAX,
{
    let e = c.values_weights.value_weights.entries@;
    let f = |id: NilOrVal<ValueId<Ctx>>| casts::<Ctx>(kv, k, id);
    lemma_power_le(vals, voted::<Ctx>(kv, k));
    assert forall|i: int| 0 <= i < e.len() implies (#[trigger] e[i]).1 == power(vals, f(e[i].0)) by {
        lemma_at(e, i);
        assert(c.values_weights.wt(e[i].0) == e[i].1);
    }
    assert forall|i: int, j: int, a: Ctx::Address| #![trigger f(e[i].0)(a), f(e[j].0)(a)] 0 <= i < j < e.len() implies !(f(e[i].0)(a) && f(e[j].0)(a)) by {
        assert(e[i].0 != e[j].0);
        lemma_idx::<Ctx>(kv, k, a);
    }
    lemma_weight_sum(vals, e, f);
    let all = |a: Ctx::Address| exists|i: int| 0 <= i < e.len() && #[trigger] f(e[i].0)(a);
    let v = voted::<Ctx>(kv, k);
    assert forall|x: int| 0 <= x < vals.len() && all((#[trigger] vals[x]).0) implies v(vals[x].0) by {
        let a = vals[x].0;
        let i = choose|i: int| 0 <= i < e.len() && #[trigger] f(e[i].0)(a);
        let j = choose|j: int| 0 <= j < kv.len() && #[trigger] is_vote::<Ctx>(kv[j], k, a) && kv[j].message.value == e[i].0;
        assert(is_vote::<Ctx>(kv[j], k, a));
    }
    assert forall|x: int| 0 <= x < vals.len() && v((#[trigger] vals[x]).0) && !all(vals[x].0) implies vals[x].1 == 0 by {
        let a = vals[x].0;
        let j = choose|j: int| 0 <= j < kv.len() && #[trigger] is_vote::<Ctx>(kv[j], k, a);
        let id = kv[j].message.value;
        assert(f(id)(a));
        lemma_find(e, id);
        if find(e, id) >= 0 { assert(f(e[find(e, id)].0)(a)); }
        assert(c.values_weights.wt(id) == 0);
        assert(vals[x] == (a, vals[x].1));
        lemma_power_has(vals, casts::<Ctx>(kv, k, id), a, vals[x].1);
    }
    lemma_power_zero(vals, all, v);
}

impl<Ctx: Context> VoteCount<Ctx> {
    /// Create a new `VoteCount` instance.
    // [port, T5]
    pub fn new() -> (r: Self)
        ensures forall|vals: Seq<(Ctx::Address, nat)>, k: VoteType| #[trigger] count_ok::<Ctx>(r, vals, Seq::empty(), k),
    {
        let r = VoteCount { values_weights: ValuesWeights::new(), validator_addresses: VecSet::new() };
        proof {
            let none = Seq::<SignedVote<Ctx>>::empty();
            assert forall|vals: Seq<(Ctx::Address, nat)>, k: VoteType| #[trigger] count_ok::<Ctx>(r, vals, none, k) by {
                assert forall|id: NilOrVal<ValueId<Ctx>>| #[trigger] r.values_weights.wt(id) == tally::<Ctx>(vals, none, k, id) by {
                    lemma_power_none(vals, casts::<Ctx>(none, k, id));
                }
            }
        }
        r
    }

    /// Add vote for a value (or nil) to the count, returning the new weight for that value.
    /// If the validator has already voted, this vote will be ignored.
    pub fn add(&mut self, vote: &Vote<Ctx>, weight: VotingPower, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>, Ghost(v): Ghost<SignedVote<Ctx>>) -> (r: VotingPower)
        requires
            count_ok::<Ctx>(*old(self), vals, kv, vote.typ), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
            weighs(vals, vote.validator_address, weight as nat), v.message == *vote,
            idx::<Ctx>(kv, vote.typ, vote.validator_address) < 0,
        ensures
            count_ok::<Ctx>(*self, vals, added::<Ctx>(kv, v, false), vote.typ),
            r == self.values_weights.wt(vote.value),
    {
        let ghost k = vote.typ;
        let ghost kv2 = added::<Ctx>(kv, v, false);
        let ghost a0 = vote.validator_address;
        proof {
            lemma_idx::<Ctx>(kv, k, a0);
            lemma_added::<Ctx>(kv, v, false);
            assert(!voted::<Ctx>(kv, k)(a0));
            assert(!casts::<Ctx>(kv, k, vote.value)(a0));
            assert forall|a: Ctx::Address| #[trigger] casts::<Ctx>(kv2, k, vote.value)(a) == (casts::<Ctx>(kv, k, vote.value)(a) || a == a0) by {
                assert(is_vote::<Ctx>(v, k, a) == (a == a0));
            }
            lemma_power_insert(vals, casts::<Ctx>(kv, k, vote.value), casts::<Ctx>(kv2, k, vote.value), a0, weight as nat);
            lemma_power_le(vals, casts::<Ctx>(kv2, k, vote.value));
        }
        if self.validator_addresses.contains(vote.validator_address()) {
            // Validator has already voted, ignore this vote
            self.values_weights.get(vote.value())
        } else {
            self.validator_addresses.insert(vote.validator_address().clone());
            let r = self.values_weights.add(vote.value().clone(), weight);
            proof {
                assert forall|id: NilOrVal<ValueId<Ctx>>| #[trigger] self.values_weights.wt(id) == tally::<Ctx>(vals, kv2, k, id) by {
                    if id != vote.value {
                        assert forall|x: int| 0 <= x < vals.len() implies casts::<Ctx>(kv, k, id)((#[trigger] vals[x]).0) == casts::<Ctx>(kv2, k, id)(vals[x].0) by {
                            if vals[x].0 == a0 { assert(is_vote::<Ctx>(v, k, a0)); assert(!casts::<Ctx>(kv, k, id)(a0)); }
                        }
                        lemma_power_ext(vals, casts::<Ctx>(kv, k, id), casts::<Ctx>(kv2, k, id));
                    }
                    assert(old(self).values_weights.wt(id) == tally::<Ctx>(vals, kv, k, id));
                }
            }
            r
        }
    }

    /// Replace a validator's tallied vote for `old_value` with one for `new_value`,
    /// transferring the given weight between the two values.
    pub fn replace(&mut self, old_value: &NilOrVal<ValueId<Ctx>>, new_value: &NilOrVal<ValueId<Ctx>>, weight: VotingPower,
        Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>, Ghost(v): Ghost<SignedVote<Ctx>>)
        requires
            count_ok::<Ctx>(*old(self), vals, kv, v.message.typ), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
            weighs(vals, v.message.validator_address, weight as nat), v.message.value == *new_value, conflicts::<Ctx>(kv, v),
            kv[idx::<Ctx>(kv, v.message.typ, v.message.validator_address)].message.value == *old_value,
        ensures count_ok::<Ctx>(*self, vals, added::<Ctx>(kv, v, true), v.message.typ),
    {
        let ghost k = v.message.typ;
        let ghost kv2 = added::<Ctx>(kv, v, true);
        let ghost a0 = v.message.validator_address;
        proof {
            lemma_idx::<Ctx>(kv, k, a0);
            lemma_added::<Ctx>(kv, v, true);
            let i0 = idx::<Ctx>(kv, k, a0);
            assert(is_vote::<Ctx>(kv[i0], k, a0));
            assert(casts::<Ctx>(kv, k, *old_value)(a0));
            assert(!casts::<Ctx>(kv, k, *new_value)(a0));
            assert forall|a: Ctx::Address| #[trigger] casts::<Ctx>(kv, k, *old_value)(a) == (casts::<Ctx>(kv2, k, *old_value)(a) || a == a0) by {
                assert(is_vote::<Ctx>(v, k, a) == (a == a0));
            }
            assert(is_vote::<Ctx>(v, k, a0));
            assert(!casts::<Ctx>(kv2, k, *old_value)(a0));
            lemma_power_insert(vals, casts::<Ctx>(kv2, k, *old_value), casts::<Ctx>(kv, k, *old_value), a0, weight as nat);
            assert forall|a: Ctx::Address| #[trigger] casts::<Ctx>(kv2, k, *new_value)(a) == (casts::<Ctx>(kv, k, *new_value)(a) || a == a0) by {
                assert(is_vote::<Ctx>(v, k, a) == (a == a0));
            }
            lemma_power_insert(vals, casts::<Ctx>(kv, k, *new_value), casts::<Ctx>(kv2, k, *new_value), a0, weight as nat);
            lemma_power_le(vals, casts::<Ctx>(kv2, k, *new_value));
            assert(self.values_weights.wt(*old_value) == tally::<Ctx>(vals, kv, k, *old_value));
            assert(self.values_weights.wt(*new_value) == tally::<Ctx>(vals, kv, k, *new_value));
        }
        self.values_weights.sub(old_value, weight);
        self.values_weights.add(new_value.clone(), weight);
        proof {
            assert forall|id: NilOrVal<ValueId<Ctx>>| #[trigger] self.values_weights.wt(id) == tally::<Ctx>(vals, kv2, k, id) by {
                assert(old(self).values_weights.wt(id) == tally::<Ctx>(vals, kv, k, id));
                if id != *new_value && id != *old_value {
                    assert forall|x: int| 0 <= x < vals.len() implies casts::<Ctx>(kv, k, id)((#[trigger] vals[x]).0) == casts::<Ctx>(kv2, k, id)(vals[x].0) by {
                        if vals[x].0 == a0 { assert(is_vote::<Ctx>(v, k, a0)); assert(!casts::<Ctx>(kv, k, id)(a0)); }
                    }
                    lemma_power_ext(vals, casts::<Ctx>(kv, k, id), casts::<Ctx>(kv2, k, id));
                }
            }
            assert forall|a: Ctx::Address| #[trigger] self.validator_addresses.has(a) == voted::<Ctx>(kv2, k)(a) by {
                assert(old(self).validator_addresses.has(a) == voted::<Ctx>(kv, k)(a));
                assert(voted::<Ctx>(kv, k)(a0)) by { assert(is_vote::<Ctx>(kv[idx::<Ctx>(kv, k, a0)], k, a0)); }
            }
        }
    }

    /// Return the weight of votes for the given value (or nil).
    pub fn get(&self, value: &NilOrVal<ValueId<Ctx>>) -> (r: VotingPower)
        requires self.values_weights.wf(),
        ensures r == self.values_weights.wt(*value),
    { self.values_weights.get(value) }

    /// Return the sum of the weights of votes for all values, including nil.
    pub fn sum(&self) -> (r: VotingPower)
        requires weight_sum(self.values_weights.value_weights.entries@) <= u64::MAX,
        ensures r == weight_sum(self.values_weights.value_weights.entries@),
    { self.values_weights.sum() }

    /// Return whether or not the threshold is met, ie. if we have a quorum for that threshold.
    pub fn is_threshold_met(&self, threshold: Threshold<ValueId<Ctx>>, param: ThresholdParam, total_weight: VotingPower) -> (b: bool)
        requires self.values_weights.wf(), weight_sum(self.values_weights.value_weights.entries@) <= u64::MAX,
        ensures b == match threshold {
            Threshold::Value(v) => met(param, self.values_weights.wt(NilOrVal::Val(v)) as int, total_weight as int),
            Threshold::Nil => met(param, self.values_weights.wt(NilOrVal::Nil) as int, total_weight as int),
            Threshold::Any => met(param, weight_sum(self.values_weights.value_weights.entries@) as int, total_weight as int),
            Threshold::Unreached => false,
        },
    {
        match threshold {
            Threshold::Value(value) => {
                let weight = self.values_weights.get(&NilOrVal::Val(value));
                param.is_met(weight, total_weight)
            }

            Threshold::Nil => {
                let weight = self.values_weights.get(&NilOrVal::Nil);
                param.is_met(weight, total_weight)
            }

            Threshold::Any => {
                let sum_weight = self.values_weights.sum();
                param.is_met(sum_weight, total_weight)
            }

            Threshold::Unreached => false,
        }
    }
}

} // verus!
