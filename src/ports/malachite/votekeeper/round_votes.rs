//! For tallying all the votes for a single round.
use vstd::prelude::*;
use super::super::types::*;
use super::tally::*;
use super::count::*;
use super::value_weights::*;
use crate::protocol::Tendermint::types::{power, total, lemma_power_ext};

verus! {

/// Tracks all the votes for a single round.
pub struct RoundVotes<Ctx: Context> {
    /// The prevotes for this round.
    pub prevotes: VoteCount<Ctx>,
    /// The precommits for this round.
    pub precommits: VoteCount<Ctx>,
}

/// Both counts are those of the stored votes.
pub open spec fn votes_ok<Ctx: Context>(r: RoundVotes<Ctx>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>) -> bool {
    &&& count_ok::<Ctx>(r.prevotes, vals, kv, VoteType::Prevote)
    &&& count_ok::<Ctx>(r.precommits, vals, kv, VoteType::Precommit)
}

/// A count stays right when no vote of its type changes what it says.
pub proof fn lemma_count_same<Ctx: Context>(c: VoteCount<Ctx>, vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, kv2: Seq<SignedVote<Ctx>>, k: VoteType)
    requires
        count_ok::<Ctx>(c, vals, kv, k),
        forall|a: Ctx::Address| #[trigger] voted::<Ctx>(kv2, k)(a) == voted::<Ctx>(kv, k)(a),
        forall|id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address| #[trigger] casts::<Ctx>(kv2, k, id)(a) == casts::<Ctx>(kv, k, id)(a),
    ensures count_ok::<Ctx>(c, vals, kv2, k),
{
    assert forall|id: NilOrVal<ValueId<Ctx>>| #[trigger] c.values_weights.wt(id) == tally::<Ctx>(vals, kv2, k, id) by {
        assert(c.values_weights.wt(id) == tally::<Ctx>(vals, kv, k, id));
        lemma_power_ext(vals, casts::<Ctx>(kv, k, id), casts::<Ctx>(kv2, k, id));
    }
    assert forall|a: Ctx::Address| #[trigger] c.validator_addresses.has(a) == voted::<Ctx>(kv2, k)(a) by {
        assert(voted::<Ctx>(kv2, k)(a) == voted::<Ctx>(kv, k)(a));
    }
}

impl<Ctx: Context> RoundVotes<Ctx> {
    /// Create a new `RoundVotes` instance.
    pub fn new() -> (r: Self)
        ensures forall|vals: Seq<(Ctx::Address, nat)>| #[trigger] votes_ok::<Ctx>(r, vals, Seq::empty()),
    { RoundVotes { prevotes: VoteCount::new(), precommits: VoteCount::new() } }

    /// Return the prevotes for this round.
    pub fn prevotes(&self) -> (r: &VoteCount<Ctx>) ensures *r == self.prevotes { &self.prevotes }

    /// Return the precommits for this round.
    pub fn precommits(&self) -> (r: &VoteCount<Ctx>) ensures *r == self.precommits { &self.precommits }

    /// Add a vote to the round, of the given type.
    pub fn add_vote(&mut self, vote: &Vote<Ctx>, weight: VotingPower, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>, Ghost(v): Ghost<SignedVote<Ctx>>) -> (r: VotingPower)
        requires
            votes_ok::<Ctx>(*old(self), vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
            weighs(vals, vote.validator_address, weight as nat), v.message == *vote,
            idx::<Ctx>(kv, vote.typ, vote.validator_address) < 0,
        ensures votes_ok::<Ctx>(*self, vals, added::<Ctx>(kv, v, false)), r == tally::<Ctx>(vals, added::<Ctx>(kv, v, false), vote.typ, vote.value),
    {
        let ghost kv2 = added::<Ctx>(kv, v, false);
        proof { lemma_added::<Ctx>(kv, v, false); }
        match vote.vote_type() {
            VoteType::Prevote => {
                proof { lemma_count_same::<Ctx>(self.precommits, vals, kv, kv2, VoteType::Precommit); }
                self.prevotes.add(vote, weight, Ghost(vals), Ghost(kv), Ghost(v))
            },
            VoteType::Precommit => {
                proof { lemma_count_same::<Ctx>(self.prevotes, vals, kv, kv2, VoteType::Prevote); }
                self.precommits.add(vote, weight, Ghost(vals), Ghost(kv), Ghost(v))
            },
        }
    }

    /// Replace a validator's tallied vote of the given type with one for a
    /// different value, transferring the given weight to the new value.
    pub fn replace_vote(&mut self, vote_type: VoteType, old_value: &NilOrVal<ValueId<Ctx>>, new_value: &NilOrVal<ValueId<Ctx>>, weight: VotingPower,
        Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>, Ghost(v): Ghost<SignedVote<Ctx>>)
        requires
            votes_ok::<Ctx>(*old(self), vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX, vote_type == v.message.typ,
            weighs(vals, v.message.validator_address, weight as nat), v.message.value == *new_value, conflicts::<Ctx>(kv, v),
            kv[idx::<Ctx>(kv, v.message.typ, v.message.validator_address)].message.value == *old_value,
        ensures votes_ok::<Ctx>(*self, vals, added::<Ctx>(kv, v, true)),
    {
        let ghost kv2 = added::<Ctx>(kv, v, true);
        proof {
            lemma_idx::<Ctx>(kv, v.message.typ, v.message.validator_address);
            lemma_added::<Ctx>(kv, v, true);
        }
        match vote_type {
            VoteType::Prevote => {
                proof { lemma_count_same::<Ctx>(self.precommits, vals, kv, kv2, VoteType::Precommit); }
                self.prevotes.replace(old_value, new_value, weight, Ghost(vals), Ghost(kv), Ghost(v))
            },
            VoteType::Precommit => {
                proof { lemma_count_same::<Ctx>(self.prevotes, vals, kv, kv2, VoteType::Prevote); }
                self.precommits.replace(old_value, new_value, weight, Ghost(vals), Ghost(kv), Ghost(v))
            },
        }
    }

    /// Get the weight of the vote for the given value.
    pub fn get_weight(&self, vote_type: VoteType, value: &NilOrVal<ValueId<Ctx>>, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>) -> (r: VotingPower)
        requires votes_ok::<Ctx>(*self, vals, kv),
        ensures r == tally::<Ctx>(vals, kv, vote_type, *value),
    {
        match vote_type {
            VoteType::Prevote => self.prevotes.get(value),
            VoteType::Precommit => self.precommits.get(value),
        }
    }

    /// Get the sum of the weights of the votes of the given type.
    pub fn weight_sum(&self, vote_type: VoteType, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>) -> (r: VotingPower)
        requires votes_ok::<Ctx>(*self, vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
        ensures r == tally_any::<Ctx>(vals, kv, vote_type),
    {
        proof {
            lemma_count_sum::<Ctx>(self.prevotes, vals, kv, VoteType::Prevote);
            lemma_count_sum::<Ctx>(self.precommits, vals, kv, VoteType::Precommit);
        }
        match vote_type {
            VoteType::Prevote => self.prevotes.sum(),
            VoteType::Precommit => self.precommits.sum(),
        }
    }

    /// Get the sum of the weights of the votes, prevotes and precommits, for the given value.
    /// The driver does not call it. It panics if the two together do not fit in 64 bits.
    pub fn combined_weight(&self, value: &NilOrVal<ValueId<Ctx>>, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>) -> (r: VotingPower)
        requires votes_ok::<Ctx>(*self, vals, kv), 2 * total(vals) <= u64::MAX,
        ensures r == tally::<Ctx>(vals, kv, VoteType::Prevote, *value) + tally::<Ctx>(vals, kv, VoteType::Precommit, *value),
    {
        proof {
            lemma_power_le(vals, casts::<Ctx>(kv, VoteType::Prevote, *value));
            lemma_power_le(vals, casts::<Ctx>(kv, VoteType::Precommit, *value));
        }
        self.prevotes.get(value) + self.precommits.get(value)
    }

    /// Return whether or not the threshold is met, ie. if we have a quorum for that threshold.
    pub fn is_threshold_met(&self, vote_type: VoteType, threshold: Threshold<ValueId<Ctx>>, param: ThresholdParam, total_weight: VotingPower,
        Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(kv): Ghost<Seq<SignedVote<Ctx>>>) -> (b: bool)
        requires votes_ok::<Ctx>(*self, vals, kv), one_each::<Ctx>(kv), distinct(vals), total(vals) <= u64::MAX,
        ensures b == match threshold {
            Threshold::Value(v) => met(param, tally::<Ctx>(vals, kv, vote_type, NilOrVal::Val(v)) as int, total_weight as int),
            Threshold::Nil => met(param, tally::<Ctx>(vals, kv, vote_type, NilOrVal::Nil) as int, total_weight as int),
            Threshold::Any => met(param, tally_any::<Ctx>(vals, kv, vote_type) as int, total_weight as int),
            Threshold::Unreached => false,
        },
    {
        proof {
            lemma_count_sum::<Ctx>(self.prevotes, vals, kv, VoteType::Prevote);
            lemma_count_sum::<Ctx>(self.precommits, vals, kv, VoteType::Precommit);
        }
        match vote_type {
            VoteType::Prevote => self.prevotes.is_threshold_met(threshold, param, total_weight),
            VoteType::Precommit => self.precommits.is_threshold_met(threshold, param, total_weight),
        }
    }
}

} // verus!
