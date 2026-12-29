//! For tallying votes and emitting messages when certain thresholds are reached.
use vstd::prelude::*;
use super::super::types::*;
use super::super::map::*;
use super::tally::*;
use super::count::*;
use super::round_votes::*;
use super::round_weights::*;
use super::evidence::*;
use crate::protocol::Tendermint::types::{power, total, lemma_power_mono};

verus! {

/// Messages emitted by the vote keeper
pub enum Output<Id> {
    /// We have a quorum of prevotes for some value or nil
    PolkaAny,
    /// We have a quorum of prevotes for nil
    PolkaNil,
    /// We have a quorum of prevotes for specific value
    PolkaValue(Id),
    /// We have a quorum of precommits for some value or nil
    PrecommitAny,
    /// We have a quorum of precommits for a specific value
    PrecommitValue(Id),
    /// We have f+1 honest votes for a value at a higher round
    SkipRound(Round),
}

impl<Id: Leaf> Leaf for Output<Id> {
    // [port, T9]
    fn clone(&self) -> (r: Self) {
        match self {
            Output::PolkaAny => Output::PolkaAny,
            Output::PolkaNil => Output::PolkaNil,
            Output::PolkaValue(v) => Output::PolkaValue(v.clone()),
            Output::PrecommitAny => Output::PrecommitAny,
            Output::PrecommitValue(v) => Output::PrecommitValue(v.clone()),
            Output::SkipRound(r) => Output::SkipRound(*r),
        }
    }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) {
        match (self, other) {
            (Output::PolkaAny, Output::PolkaAny) => true,
            (Output::PolkaNil, Output::PolkaNil) => true,
            (Output::PolkaValue(a), Output::PolkaValue(b)) => a.eq(b),
            (Output::PrecommitAny, Output::PrecommitAny) => true,
            (Output::PrecommitValue(a), Output::PrecommitValue(b)) => a.eq(b),
            (Output::SkipRound(a), Output::SkipRound(b)) => *a == *b,
            _ => false,
        }
    }
}

/// Number of votes a validator casts per round: one prevote and one precommit.
const VOTES_PER_VALIDATOR_PER_ROUND: usize = 2;

/// Keeps track of votes and emitted outputs for a given round.
pub struct PerRound<Ctx: Context> {
    /// The votes for this round.
    pub votes: RoundVotes<Ctx>,
    /// The addresses and their weights for this round.
    pub addresses_weights: RoundWeights<Ctx::Address>,
    /// All the votes received for this round.
    pub received_votes: Vec<SignedVote<Ctx>>,
    /// The emitted outputs for this round.
    pub emitted_outputs: VecSet<Output<ValueId<Ctx>>>,
    /// The polka certificate for this round, if any.
    pub polka_certificate: Option<PolkaCertificate<Ctx>>,
}

/// Errors can that be yielded when recording a vote.
pub enum RecordVoteError<Ctx: Context> {
    /// Attempted to record a conflicting vote.
    ConflictingVote {
        /// The vote already recorded.
        existing: SignedVote<Ctx>,
        /// The conflicting vote.
        conflicting: SignedVote<Ctx>,
    },
}

impl<Ctx: Context> PerRound<Ctx> {
    /// The counters are those of the stored votes, which are of round `r` and of validators, one of each type from each.
    pub open spec fn wf(&self, vals: Seq<(Ctx::Address, nat)>, r: Round) -> bool {
        &&& one_each::<Ctx>(self.received_votes@)
        &&& forall|i: int| 0 <= i < self.received_votes@.len() ==> (#[trigger] self.received_votes@[i]).message.round == r
        &&& votes_ok::<Ctx>(self.votes, vals, self.received_votes@)
        &&& weights_ok::<Ctx>(self.addresses_weights, vals, self.received_votes@)
    }

    /// Whatever was said of the round rests on its stored votes, and a value with two thirds of the prevotes has its certificate.
    pub open spec fn sound(&self, vals: Seq<(Ctx::Address, nat)>, r: Round) -> bool {
        &&& forall|o: Output<ValueId<Ctx>>| #[trigger] self.emitted_outputs.has(o) ==> backed::<Ctx>(vals, self.received_votes@, r, o)
        &&& forall|id: ValueId<Ctx>| two_thirds(vals, #[trigger] tally::<Ctx>(vals, self.received_votes@, VoteType::Prevote, NilOrVal::Val(id))) ==> self.polka_certificate is Some
    }

    /// Create a new `PerRound` instance with pre-allocated capacity for the expected number of votes.
    /// The room is for two votes of each validator at most. What it is measured by is a validator set that somebody has, not a number.
    // [port, T5, T8, T9]
    pub fn with_expected_number_of_votes(num_votes: usize, Tracked(validator_set): Tracked<&Ctx::ValidatorSet>) -> (p: Self)
        requires num_votes <= 2 * validator_set.vals().len(),
        ensures
            forall|vals: Seq<(Ctx::Address, nat)>, r: Round| #[trigger] p.wf(vals, r),
            forall|vals: Seq<(Ctx::Address, nat)>, r: Round| #[trigger] p.sound(vals, r),
            p.received_votes@ == Seq::<SignedVote<Ctx>>::empty(), p.polka_certificate is None,
            forall|o: Output<ValueId<Ctx>>| !#[trigger] p.emitted_outputs.has(o),
    {
        let p = PerRound {
            votes: RoundVotes::new(),
            addresses_weights: RoundWeights::new(),
            received_votes: Vec::with_capacity(num_votes),
            emitted_outputs: VecSet::new(),
            polka_certificate: None,
        };
        assert(p.received_votes@ =~= Seq::empty());
        assert forall|vals: Seq<(Ctx::Address, nat)>, r: Round| #[trigger] p.wf(vals, r) by {
            assert(votes_ok::<Ctx>(p.votes, vals, Seq::empty()));
        }
        assert forall|vals: Seq<(Ctx::Address, nat)>, r: Round| #[trigger] p.sound(vals, r) by {
            assert forall|id: ValueId<Ctx>| !two_thirds(vals, #[trigger] tally::<Ctx>(vals, p.received_votes@, VoteType::Prevote, NilOrVal::Val(id))) by {
                lemma_power_none(vals, casts::<Ctx>(p.received_votes@, VoteType::Prevote, NilOrVal::Val(id)));
            }
        }
        p
    }

    /// [port, T6] the `position` search of upstream's `add` and `get_vote`
    fn find_vote(&self, vote_type: VoteType, address: &Ctx::Address) -> (r: Option<usize>)
        requires one_each::<Ctx>(self.received_votes@),
        ensures match r {
            Some(i) => i < self.received_votes@.len() && i == idx::<Ctx>(self.received_votes@, vote_type, *address)
                && is_vote::<Ctx>(self.received_votes@[i as int], vote_type, *address),
            None => idx::<Ctx>(self.received_votes@, vote_type, *address) < 0,
        },
    {
        let mut i: usize = 0;
        proof { lemma_idx::<Ctx>(self.received_votes@, vote_type, *address); }
        while i < self.received_votes.len()
            invariant
                one_each::<Ctx>(self.received_votes@), 0 <= i <= self.received_votes@.len(),
                forall|j: int| 0 <= j < i ==> !#[trigger] is_vote::<Ctx>(self.received_votes@[j], vote_type, *address),
            decreases self.received_votes@.len() - i,
        {
            let v = &self.received_votes[i];
            if v.message.vote_type() == vote_type && v.message.validator_address().eq(address) {
                assert(is_vote::<Ctx>(self.received_votes@[i as int], vote_type, *address));
                proof { lemma_idx::<Ctx>(self.received_votes@, vote_type, *address); }
                return Some(i);
            }
            i += 1;
        }
        proof { lemma_idx::<Ctx>(self.received_votes@, vote_type, *address); }
        None
    }

    /// Add a vote to the round, checking for conflicts.
    ///
    /// A vote from the same validator and type as one already stored is not
    /// replaced, and a [`RecordVoteError::ConflictingVote`] is returned when it
    /// is for a conflicting value, unless `replace_on_conflict` is set, in
    /// which case the incoming vote supersedes the stored one and the tallied
    /// weight is transferred to its value. The conflict is returned in both
    /// cases so the caller can record the equivocation.
    // [port, T1, T6, T9]
    pub fn add(&mut self, vote: SignedVote<Ctx>, weight: VotingPower, replace_on_conflict: bool, Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>) -> (res: Result<(), RecordVoteError<Ctx>>)
        requires
            old(self).wf(vals, vote.message.round), distinct(vals), total(vals) <= u64::MAX,
            weighs(vals, vote.message.validator_address, weight as nat),
        ensures
            self.wf(vals, vote.message.round),
            self.received_votes@ == added::<Ctx>(old(self).received_votes@, vote, replace_on_conflict),
            self.emitted_outputs == old(self).emitted_outputs, self.polka_certificate == old(self).polka_certificate,
            match res {
                Ok(()) => !conflicts::<Ctx>(old(self).received_votes@, vote),
                Err(RecordVoteError::ConflictingVote { existing, conflicting }) => conflicts::<Ctx>(old(self).received_votes@, vote) && conflicting == vote
                    && existing == old(self).received_votes@[idx::<Ctx>(old(self).received_votes@, vote.message.typ, vote.message.validator_address)],
            },
    {
        let ghost kv = self.received_votes@;
        let ghost kv2 = added::<Ctx>(kv, vote, replace_on_conflict);
        proof {
            lemma_added::<Ctx>(kv, vote, replace_on_conflict);
            assert forall|i: int| 0 <= i < kv2.len() implies (#[trigger] kv2[i]).message.round == vote.message.round by {
                assert(kv2[i] == vote || kv.contains(kv2[i]));
            }
        }
        let existing_idx = self.find_vote(vote.message.vote_type(), vote.message.validator_address());

        if let Some(idx) = existing_idx {
            proof {
                assert(seen::<Ctx>(kv)(vote.message.validator_address));
                assert(is_vote::<Ctx>(kv[idx as int], vote.message.typ, vote.message.validator_address));
                assert(voted::<Ctx>(kv, vote.message.typ)(vote.message.validator_address));
            }
            if !self.received_votes[idx].message.value().eq(vote.message.value()) {
                // This is an equivocating vote.
                let existing = self.received_votes[idx].clone();

                if replace_on_conflict {
                    // A certified vote supersedes the stored one: transfer the
                    // tallied weight to its value and store it in place.
                    let old_value = existing.message.value().clone();
                    self.votes.replace_vote(vote.message.vote_type(), &old_value, vote.message.value(), weight, Ghost(vals), Ghost(kv), Ghost(vote));
                    let conflicting = vote.clone();
                    self.received_votes.set(idx, vote);
                    assert(self.received_votes@ =~= kv2);
                    return Err(RecordVoteError::ConflictingVote { existing, conflicting });
                }

                return Err(RecordVoteError::ConflictingVote { existing, conflicting: vote });
            }
            // Upgrade the stored vote if the incoming one carries an extension
            // while the stored vote lacks one.
            if self.received_votes[idx].message.extension().is_none() && vote.message.extension().is_some() {
                proof {
                    assert forall|k: VoteType, id: NilOrVal<ValueId<Ctx>>, a: Ctx::Address| #[trigger] casts::<Ctx>(kv2, k, id)(a) == casts::<Ctx>(kv, k, id)(a) by {
                        lemma_idx::<Ctx>(kv, k, a);
                        if is_vote::<Ctx>(vote, k, a) {
                            assert(casts::<Ctx>(kv, k, id)(a) == (id == vote.message.value)) by {
                                if id == vote.message.value { assert(is_vote::<Ctx>(kv[idx as int], k, a)); }
                            }
                        }
                    }
                    lemma_count_same::<Ctx>(self.votes.prevotes, vals, kv, kv2, VoteType::Prevote);
                    lemma_count_same::<Ctx>(self.votes.precommits, vals, kv, kv2, VoteType::Precommit);
                }
                self.received_votes.set(idx, vote);
                assert(self.received_votes@ =~= kv2);
            }
            return Ok(());
        }

        // Tally this vote
        self.votes.add_vote(&vote.message, weight, Ghost(vals), Ghost(kv), Ghost(vote));

        // Update the weight of the validator
        self.addresses_weights.set_once(vote.message.validator_address(), weight);

        // Add the vote to the received votes
        self.received_votes.push(vote);
        proof {
            assert(self.received_votes@ =~= kv2);
            assert(added::<Ctx>(kv, vote, false) == kv2);
            assert forall|a: Ctx::Address| (#[trigger] self.addresses_weights.map.spec_get(a)) is Some <==> seen::<Ctx>(kv2)(a) by {
                assert(old(self).addresses_weights.map.spec_get(a) is Some <==> seen::<Ctx>(kv)(a));
            }
        }

        Ok(())
    }

    /// Return the vote of the given type received from the given validator.
    // [port, T6, T8, T9]
    pub fn get_vote(&self, vote_type: VoteType, address: &Ctx::Address) -> (r: Option<&SignedVote<Ctx>>)
        requires one_each::<Ctx>(self.received_votes@),
        ensures match r {
            Some(v) => idx::<Ctx>(self.received_votes@, vote_type, *address) >= 0 && *v == self.received_votes@[idx::<Ctx>(self.received_votes@, vote_type, *address)],
            None => idx::<Ctx>(self.received_votes@, vote_type, *address) < 0,
        },
    { match self.find_vote(vote_type, address) { Some(i) => Some(&self.received_votes[i]), None => None } }

    /// Return the votes for this round.
    pub fn received_votes(&self) -> (r: &Vec<SignedVote<Ctx>>) ensures *r == self.received_votes { &self.received_votes }

    /// Return precommits for the given value in this round.
    // [port, T6, T8, T9]
    pub fn precommits_for_value(&self, value_id: &ValueId<Ctx>) -> (r: Vec<SignedVote<Ctx>>)
        ensures r@ == self.received_votes@.filter(votes_for::<Ctx>(VoteType::Precommit, NilOrVal::Val(*value_id))),
    { filter_votes::<Ctx>(&self.received_votes, VoteType::Precommit, &NilOrVal::Val(value_id.clone())) }

    /// Return the polka certificate observed for this round, if any.
    pub fn polka_certificate(&self) -> (r: Option<&PolkaCertificate<Ctx>>)
        ensures match r { Some(c) => self.polka_certificate == Some(*c), None => self.polka_certificate is None },
    { self.polka_certificate.as_ref() }
}

/// The votes of type `k` for `id`.
pub open spec fn votes_for<Ctx: Context>(k: VoteType, id: NilOrVal<ValueId<Ctx>>) -> spec_fn(SignedVote<Ctx>) -> bool {
    |v: SignedVote<Ctx>| v.message.typ == k && v.message.value == id
}

/// [port, T6] `votes.iter().filter(..).cloned().collect()`
fn filter_votes<Ctx: Context>(votes: &Vec<SignedVote<Ctx>>, k: VoteType, id: &NilOrVal<ValueId<Ctx>>) -> (r: Vec<SignedVote<Ctx>>)
    ensures r@ == votes@.filter(votes_for::<Ctx>(k, *id)),
{
    let ghost p = votes_for::<Ctx>(k, *id);
    let mut out: Vec<SignedVote<Ctx>> = Vec::new();
    let mut i: usize = 0;
    while i < votes.len()
        invariant 0 <= i <= votes@.len(), p == votes_for::<Ctx>(k, *id), out@ == votes@.take(i as int).filter(p),
        decreases votes@.len() - i,
    {
        proof {
            assert(votes@.take(i + 1).drop_last() =~= votes@.take(i as int));
            assert(votes@.take(i + 1).last() == votes@[i as int]);
            reveal(Seq::filter);
        }
        let v = &votes[i];
        if v.message.vote_type() == k && v.message.value().eq(id) { out.push(v.clone()); }
        i += 1;
    }
    assert(votes@.take(i as int) =~= votes@);
    out
}

/// Filtering for less and then for more is filtering for more.
proof fn lemma_filter_twice<T>(s: Seq<T>, p: spec_fn(T) -> bool, q: spec_fn(T) -> bool)
    requires forall|x: T| #[trigger] q(x) ==> p(x),
    ensures s.filter(p).filter(q) == s.filter(q),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_filter_twice(s.drop_last(), p, q);
        let x = s.last();
        let d = s.drop_last().filter(p);
        if p(x) { assert(d.push(x).drop_last() =~= d); }
    }
}

// ---------------------------------------------------------------
// Thresholds, over the stored votes
// ---------------------------------------------------------------

/// More than two thirds of the voting power.
pub open spec fn two_thirds<A>(vals: Seq<(A, nat)>, w: nat) -> bool { 3 * w > 2 * total(vals) }

/// The threshold a vote of type `k` for `id` finds reached (upstream's `compute_threshold`).
pub open spec fn threshold_of<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, k: VoteType, id: NilOrVal<ValueId<Ctx>>) -> Threshold<ValueId<Ctx>> {
    if two_thirds(vals, tally::<Ctx>(vals, kv, k, id)) {
        match id { NilOrVal::Val(v) => Threshold::Value(v), NilOrVal::Nil => Threshold::Nil }
    } else if two_thirds(vals, tally_any::<Ctx>(vals, kv, k)) { Threshold::Any } else { Threshold::Unreached }
}

/// What the keeper says of a threshold (upstream's `threshold_to_output`).
pub open spec fn output_of<Id>(k: VoteType, th: Threshold<Id>, future_round: Option<Round>) -> Option<Output<Id>> {
    match (future_round, k, th) {
        // Only PrecommitValue(v) has larger priority than SkipRound(r)
        (_, VoteType::Precommit, Threshold::Value(v)) => Some(Output::PrecommitValue(v)),
        (Some(r), _, _) => Some(Output::SkipRound(r)),
        (None, _, Threshold::Unreached) => None,
        (None, VoteType::Prevote, Threshold::Any) => Some(Output::PolkaAny),
        (None, VoteType::Prevote, Threshold::Nil) => Some(Output::PolkaNil),
        (None, VoteType::Prevote, Threshold::Value(v)) => Some(Output::PolkaValue(v)),
        (None, VoteType::Precommit, _) => Some(Output::PrecommitAny),
    }
}

/// More than one third of the voting power has a stored vote.
pub open spec fn skips<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>) -> bool {
    3 * power(vals, seen::<Ctx>(kv)) > total(vals)
}

/// What the keeper has to say after storing `v`, seen from a process at round `now`.
pub open spec fn says_of<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, v: SignedVote<Ctx>, now: Round) -> Option<Output<ValueId<Ctx>>> {
    output_of(v.message.typ, threshold_of::<Ctx>(vals, kv, v.message.typ, v.message.value),
        if rv(v.message.round) > rv(now) && skips::<Ctx>(vals, kv) { Some(v.message.round) } else { None })
}

/// What stands behind an answer: two thirds of the votes of its kind, or a third of the validators in the round.
pub open spec fn backed<Ctx: Context>(vals: Seq<(Ctx::Address, nat)>, kv: Seq<SignedVote<Ctx>>, r: Round, o: Output<ValueId<Ctx>>) -> bool {
    match o {
        Output::PolkaAny | Output::PolkaNil | Output::PolkaValue(_) => two_thirds(vals, tally_any::<Ctx>(vals, kv, VoteType::Prevote)),
        Output::PrecommitAny | Output::PrecommitValue(_) => two_thirds(vals, tally_any::<Ctx>(vals, kv, VoteType::Precommit)),
        Output::SkipRound(q) => q == r && skips::<Ctx>(vals, kv),
    }
}

/// One more vote leaves the round sound.
proof fn lemma_sound<Ctx: Context>(p0: PerRound<Ctx>, p1: PerRound<Ctx>, vals: Seq<(Ctx::Address, nat)>, v: SignedVote<Ctx>, over: bool, now: Round)
    requires
        p0.sound(vals, v.message.round), one_each::<Ctx>(p0.received_votes@),
        p1.received_votes@ == added::<Ctx>(p0.received_votes@, v, over),
        forall|o: Output<ValueId<Ctx>>| #[trigger] p1.emitted_outputs.has(o) ==> p0.emitted_outputs.has(o) || says_of::<Ctx>(vals, p1.received_votes@, v, now) == Some(o),
        p0.polka_certificate is Some ==> p1.polka_certificate is Some,
        v.message.typ == VoteType::Prevote && threshold_of::<Ctx>(vals, p1.received_votes@, v.message.typ, v.message.value) is Value ==> p1.polka_certificate is Some,
    ensures p1.sound(vals, v.message.round),
{
    let (kv, kv1, r) = (p0.received_votes@, p1.received_votes@, v.message.round);
    lemma_added::<Ctx>(kv, v, over);
    lemma_power_mono(vals, seen::<Ctx>(kv), seen::<Ctx>(kv1));
    lemma_power_mono(vals, voted::<Ctx>(kv, VoteType::Prevote), voted::<Ctx>(kv1, VoteType::Prevote));
    lemma_power_mono(vals, voted::<Ctx>(kv, VoteType::Precommit), voted::<Ctx>(kv1, VoteType::Precommit));
    assert forall|o: Output<ValueId<Ctx>>| #[trigger] p1.emitted_outputs.has(o) implies backed::<Ctx>(vals, kv1, r, o) by {
        if p0.emitted_outputs.has(o) { assert(backed::<Ctx>(vals, kv, r, o)); } else {
            lemma_power_mono(vals, casts::<Ctx>(kv1, v.message.typ, v.message.value), voted::<Ctx>(kv1, v.message.typ));
        }
    }
    assert forall|id: ValueId<Ctx>| two_thirds(vals, #[trigger] tally::<Ctx>(vals, kv1, VoteType::Prevote, NilOrVal::Val(id))) implies p1.polka_certificate is Some by {
        let x = NilOrVal::Val(id);
        if !(v.message.typ == VoteType::Prevote && v.message.value == x) {
            assert forall|i: int| 0 <= i < vals.len() && casts::<Ctx>(kv1, VoteType::Prevote, x)((#[trigger] vals[i]).0) implies casts::<Ctx>(kv, VoteType::Prevote, x)(vals[i].0) by {}
            lemma_power_mono(vals, casts::<Ctx>(kv1, VoteType::Prevote, x), casts::<Ctx>(kv, VoteType::Prevote, x));
            assert(two_thirds(vals, tally::<Ctx>(vals, kv, VoteType::Prevote, x)));
        }
    }
}

/// Compute whether or not we have reached a threshold for the given value,
/// and return that threshold.
fn compute_threshold<Ctx: Context>(vote_type: VoteType, round: &PerRound<Ctx>, value: &NilOrVal<ValueId<Ctx>>, thresholds: ThresholdParams, total_weight: VotingPower,
    Ghost(vals): Ghost<Seq<(Ctx::Address, nat)>>, Ghost(r): Ghost<Round>) -> (th: Threshold<ValueId<Ctx>>)
    requires round.wf(vals, r), distinct(vals), total(vals) == total_weight, standard(thresholds),
    ensures th == threshold_of::<Ctx>(vals, round.received_votes@, vote_type, *value),
{
    let weight = round.votes.get_weight(vote_type, value, Ghost(vals), Ghost(round.received_votes@));

    // [port, T8] upstream's match guards, as nested tests in the same order
    if thresholds.quorum.is_met(weight, total_weight) {
        match value {
            NilOrVal::Val(value) => Threshold::Value(value.clone()),
            NilOrVal::Nil => Threshold::Nil,
        }
    } else {
        let weight_sum = round.votes.weight_sum(vote_type, Ghost(vals), Ghost(round.received_votes@));

        if thresholds.quorum.is_met(weight_sum, total_weight) {
            Threshold::Any
        } else {
            Threshold::Unreached
        }
    }
}

/// Map a vote type and a threshold to a state machine output.
/// Also considers an optional honest threshold for a future round.
// [port, T1]
fn threshold_to_output<Id>(typ: VoteType, threshold: Threshold<Id>, future_round: Option<Round>) -> (r: Option<Output<Id>>)
    ensures r == output_of(typ, threshold, future_round),
{
    if let Some(future_round) = future_round {
        // Only PrecommitValue(v) has larger priority than SkipRound(r)
        match (typ, threshold) {
            (VoteType::Precommit, Threshold::Value(v)) => Some(Output::PrecommitValue(v)),

            (_, _) => Some(Output::SkipRound(future_round)),
        }
    } else {
        // Thresholds for the current round
        match (typ, threshold) {
            (_, Threshold::Unreached) => None,

            (VoteType::Prevote, Threshold::Any) => Some(Output::PolkaAny),
            (VoteType::Prevote, Threshold::Nil) => Some(Output::PolkaNil),
            (VoteType::Prevote, Threshold::Value(v)) => Some(Output::PolkaValue(v)),

            (VoteType::Precommit, Threshold::Any) => Some(Output::PrecommitAny),
            (VoteType::Precommit, Threshold::Nil) => Some(Output::PrecommitAny),
            (VoteType::Precommit, Threshold::Value(v)) => Some(Output::PrecommitValue(v)),
        }
    }
}

// ---------------------------------------------------------------
// The keeper
// ---------------------------------------------------------------

/// Keeps track of votes and emits messages when thresholds are reached.
pub struct VoteKeeper<Ctx: Context> {
    /// The validator set for this height.
    pub validator_set: Ctx::ValidatorSet,
    /// The threshold parameters.
    pub threshold_params: ThresholdParams,
    /// The votes and emitted outputs for each round.
    pub per_round: VecMap<Round, PerRound<Ctx>>,
    /// Commit certificates received from outside the vote keeper (e.g. via the
    /// sync protocol), keyed by round.
    pub commit_certificates: VecMap<Round, ExtendedCommitCertificate<Ctx>>,
    /// Evidence of equivocation.
    pub evidence: EvidenceMap<Ctx>,
}

impl<Ctx: Context> VoteKeeper<Ctx> {
    /// The validators and their voting power.
    pub open spec fn vals(&self) -> Seq<(Ctx::Address, nat)> { powers(self.validator_set.vals()) }

    /// The votes stored for a round.
    pub open spec fn kv(&self, r: Round) -> Seq<SignedVote<Ctx>> {
        match self.per_round.spec_get(r) { Some(p) => p.received_votes@, None => Seq::empty() }
    }

    /// Whether the keeper has already said `o` of round `r`.
    pub open spec fn said(&self, r: Round, o: Output<ValueId<Ctx>>) -> bool {
        match self.per_round.spec_get(r) { Some(p) => p.emitted_outputs.has(o), None => false }
    }

    /// The polka certificate kept for a round.
    pub open spec fn polka(&self, r: Round) -> Option<PolkaCertificate<Ctx>> {
        match self.per_round.spec_get(r) { Some(p) => p.polka_certificate, None => None }
    }

    pub open spec fn wf(&self) -> bool {
        &&& standard(self.threshold_params)
        &&& self.per_round.wf()
        &&& forall|r: Round| (#[trigger] self.per_round.spec_get(r)) matches Some(p) ==> p.wf(self.vals(), r) && p.sound(self.vals(), r)
        &&& self.commit_certificates.wf()
        &&& forall|r: Round| (#[trigger] self.commit_certificates.spec_get(r)) matches Some(c) ==> c.round == r
        &&& self.evidence.wf()
    }

    /// What `wf` says of the stored votes.
    pub proof fn lemma_kv(&self, r: Round)
        requires self.wf(),
        ensures
            one_each::<Ctx>(self.kv(r)),
            forall|i: int| 0 <= i < self.kv(r).len() ==> (#[trigger] self.kv(r)[i]).message.round == r,
    {
    }

    /// Create a new `VoteKeeper` instance, for the given
    /// total network weight (ie. voting power) and threshold parameters.
    // [port, T5]
    pub fn new(validator_set: Ctx::ValidatorSet, threshold_params: ThresholdParams) -> (r: Self)
        requires standard(threshold_params),
        ensures
            r.wf(), r.validator_set == validator_set, r.threshold_params == threshold_params,
            forall|q: Round| #[trigger] r.kv(q) == Seq::<SignedVote<Ctx>>::empty(),
            forall|q: Round, o: Output<ValueId<Ctx>>| !#[trigger] r.said(q, o),
            forall|q: Round| (#[trigger] r.polka(q)) is None,
            forall|q: Round| (#[trigger] r.commit_certificates.spec_get(q)) is None,
            forall|a: Ctx::Address| #[trigger] r.evidence.pairs(a) == Seq::<DoubleVote<Ctx>>::empty(),
    {
        Self {
            validator_set,
            threshold_params,
            per_round: VecMap::new(),
            commit_certificates: VecMap::new(),
            evidence: EvidenceMap::new(),
        }
    }

    /// Return the total weight (ie. voting power) of the network.
    pub fn total_weight(&self) -> (r: VotingPower)
        ensures r == total(self.vals()),
    { self.validator_set.total_voting_power() }

    /// Return the votes for the given round.
    pub fn per_round(&self, round: Round) -> (r: Option<&PerRound<Ctx>>)
        requires self.wf(),
        ensures match r {
            Some(p) => self.per_round.spec_get(round) == Some(*p) && p.received_votes@ == self.kv(round) && p.wf(self.vals(), round),
            None => self.per_round.spec_get(round) is None && self.kv(round).len() == 0,
        },
    { self.per_round.get(&round) }

    /// Return the evidence of equivocation.
    pub fn evidence(&self) -> (r: &EvidenceMap<Ctx>) ensures *r == self.evidence { &self.evidence }

    /// Remove and return all recorded evidence.
    // [port, T4]
    pub fn take_evidence(&mut self) -> (r: EvidenceMap<Ctx>)
        requires old(self).wf(),
        ensures
            r == old(self).evidence, self.wf(), forall|a: Ctx::Address| #[trigger] self.evidence.pairs(a) == Seq::<DoubleVote<Ctx>>::empty(),
            *self == (VoteKeeper::<Ctx> { evidence: self.evidence, ..*old(self) }),
    { replace(&mut self.evidence, EvidenceMap::new()) }

    /// Check if we have already seen a vote.
    // [port, T1, T8]
    pub fn has_vote(&self, vote: &SignedVote<Ctx>) -> (b: bool)
        requires self.wf(),
        ensures b == ({
            let kv = self.kv(vote.message.round);
            let i = idx::<Ctx>(kv, vote.message.typ, vote.message.validator_address);
            i >= 0 && kv[i].message.value == vote.message.value && !(kv[i].message.extension is None && vote.message.extension is Some)
        }),
    {
        match self.per_round.get(&vote.message.round()) {
            None => false,
            Some(per_round) => match per_round.get_vote(vote.message.vote_type(), vote.message.validator_address()) {
                None => false,
                Some(existing) => existing.message.value().eq(vote.message.value())
                    && !(existing.message.extension().is_none() && vote.message.extension().is_some()),
            },
        }
    }

    /// A conflicting vote from this validator that would not add evidence
    /// because the per-validator cap is already full.
    // [port, T1, T8]
    pub fn is_saturated_conflict(&self, vote: &SignedVote<Ctx>) -> (b: bool)
        requires self.wf(),
        ensures b == (conflicts::<Ctx>(self.kv(vote.message.round), *vote) && self.evidence.pairs(vote.message.validator_address).len() >= MAX_EVIDENCE_PER_VALIDATOR),
    {
        let existing = match self.per_round.get(&vote.message.round()) {
            None => { return false; },
            Some(per_round) => match per_round.get_vote(vote.message.vote_type(), vote.message.validator_address()) {
                None => { return false; },
                Some(existing) => existing,
            },
        };
        !existing.message.value().eq(vote.message.value()) && self.evidence.is_full(vote.message.validator_address())
    }

    /// Apply a vote, potentially triggering an output.
    ///
    /// If a vote from the same type from the same address is already stored, it is not replaced.
    /// If an identical vote for a conflicting value is stored, an equivocation evidence is recorded.
    pub fn apply_vote(&mut self, vote: SignedVote<Ctx>, round: Round) -> (r: Option<Output<ValueId<Ctx>>>)
        requires old(self).wf(),
        ensures vote_applied::<Ctx>(*old(self), *self, vote, round, false, r),
    { self.apply_vote_inner(vote, round, false) }

    /// Apply a certified vote, potentially triggering an output.
    ///
    /// A certified vote supersedes a conflicting recorded vote (of the same type,
    /// from the same address, but for a different value) because its value was
    /// attested by a quorum of validators. An equivocation evidence is recorded.
    pub fn apply_vote_from_certificate(&mut self, vote: SignedVote<Ctx>, round: Round) -> (r: Option<Output<ValueId<Ctx>>>)
        requires old(self).wf(),
        ensures vote_applied::<Ctx>(*old(self), *self, vote, round, true, r),
    { self.apply_vote_inner(vote, round, true) }

    // [port, T1, T8, T9]
    fn apply_vote_inner(&mut self, vote: SignedVote<Ctx>, round: Round, replace_on_conflict: bool) -> (r: Option<Output<ValueId<Ctx>>>)
        requires old(self).wf(),
        ensures vote_applied::<Ctx>(*old(self), *self, vote, round, replace_on_conflict, r),
    {
        let ghost vals = self.vals();
        let ghost q = vote.message.round;
        let ghost kv = self.kv(q);
        proof { lemma_powers::<Ctx::Address, Ctx::ValidatorSet>(&self.validator_set); }
        let total_weight = self.total_weight();
        let vote_round = vote.message.round();
        // [port, T6] upstream borrows the entry (`entry(..).or_insert(..)`); here it is taken out and put back
        let entry = self.per_round.remove(&vote_round);
        // [port, T8] or_insert evaluates its argument even for an occupied entry.
        let fresh = PerRound::with_expected_number_of_votes(self.validator_set.count() * VOTES_PER_VALIDATOR_PER_ROUND, Tracked(&self.validator_set));
        let mut per_round = match entry { Some(p) => p, None => fresh };
        assert(per_round.wf(vals, q) && per_round.sound(vals, q) && per_round.received_votes@ == kv);
        let ghost p0 = per_round;

        let weight = match self.validator_set.get_by_address(vote.message.validator_address()) {
            None => {
                // Vote from unknown validator, let's discard it.
                assert(!member(vals, vote.message.validator_address));
                self.per_round.insert(vote_round, per_round);
                proof { lemma_rounds_kept::<Ctx>(*old(self), *self, q); }
                return None;
            },
            Some(validator) => validator.voting_power(),
        };
        proof {
            let vs = self.validator_set.vals();
            let i = choose|i: int| 0 <= i < vs.len() && (#[trigger] vs[i]).address == vote.message.validator_address && vs[i].voting_power == weight;
            assert(vals[i] == (vote.message.validator_address, weight as nat));
            assert(weighs(vals, vote.message.validator_address, weight as nat));
            assert(member(vals, vote.message.validator_address));
        }

        match per_round.add(vote.clone(), weight, replace_on_conflict, Ghost(vals)) {
            Ok(()) => (),
            Err(RecordVoteError::ConflictingVote { existing, conflicting }) => {
                // This is an equivocating vote
                proof { lemma_idx::<Ctx>(kv, vote.message.typ, vote.message.validator_address); }
                self.evidence.add(existing, conflicting);

                // A certified vote has already superseded the stored one inside
                // `add`; a network vote is discarded.
                if !replace_on_conflict {
                    assert(per_round.sound(vals, q));
                    self.per_round.insert(vote_round, per_round);
                    proof { lemma_rounds_kept::<Ctx>(*old(self), *self, q); }
                    return None;
                }
            },
        }
        let ghost kv2 = per_round.received_votes@;

        let threshold = compute_threshold(vote.message.vote_type(), &per_round, vote.message.value(), self.threshold_params, total_weight, Ghost(vals), Ghost(q));

        // When a value reaches a quorum, cache the corresponding certificate the
        // first time it is observed for this round. Only polka (prevote) certificates
        // are built today; a precommit branch could build commit certificates here too.
        if let Threshold::Value(value_id) = &threshold {
            if vote.message.vote_type() == VoteType::Prevote && per_round.polka_certificate.is_none() {
                let value = NilOrVal::Val(value_id.clone());
                let prevotes = filter_votes::<Ctx>(&per_round.received_votes, VoteType::Prevote, &value);
                proof {
                    lemma_filter_twice(kv2, votes_for::<Ctx>(VoteType::Prevote, value),
                        super::super::types::says::<Ctx>(VoteType::Prevote, vote.message.height, vote.message.round, value));
                }
                per_round.polka_certificate = Some(PolkaCertificate::new(vote.message.height().clone(), vote.message.round(), value_id.clone(), prevotes));
            }
        }

        proof { lemma_weights_sum::<Ctx>(per_round.addresses_weights, vals, kv2); }
        let skip_round = if round.lt(&vote.message.round())
            && self.threshold_params.honest.is_met(per_round.addresses_weights.sum(), total_weight)
        {
            Some(vote.message.round())
        } else {
            None
        };

        let output = threshold_to_output(vote.message.vote_type(), threshold, skip_round);
        assert(output == says_of::<Ctx>(vals, kv2, vote, round));

        let r = match output {
            // Ensure we do not output the same message twice
            Some(output) => if !per_round.emitted_outputs.contains(&output) {
                per_round.emitted_outputs.insert(output.clone());
                Some(output)
            } else {
                None
            },
            _ => None,
        };
        proof { lemma_sound::<Ctx>(p0, per_round, vals, vote, replace_on_conflict, round); }
        let ghost p1 = per_round;
        self.per_round.insert(vote_round, per_round);
        proof { lemma_vote_applied::<Ctx>(*old(self), *self, p0, p1, vote, round, replace_on_conflict, r); }
        r
    }

    /// Check if a threshold is met, ie. if we have a quorum for that threshold.
    // [port, T8]
    pub fn is_threshold_met(&self, round: &Round, vote_type: VoteType, threshold: Threshold<ValueId<Ctx>>) -> (b: bool)
        requires self.wf(),
        ensures b == match threshold {
            Threshold::Value(v) => two_thirds(self.vals(), tally::<Ctx>(self.vals(), self.kv(*round), vote_type, NilOrVal::Val(v))),
            Threshold::Nil => two_thirds(self.vals(), tally::<Ctx>(self.vals(), self.kv(*round), vote_type, NilOrVal::Nil)),
            Threshold::Any => two_thirds(self.vals(), tally_any::<Ctx>(self.vals(), self.kv(*round), vote_type)),
            Threshold::Unreached => false,
        },
    {
        proof { lemma_powers::<Ctx::Address, Ctx::ValidatorSet>(&self.validator_set); }
        match self.per_round.get(round) {
            Some(per_round) => per_round.votes.is_threshold_met(vote_type, threshold, self.threshold_params.quorum, self.total_weight(), Ghost(self.vals()), Ghost(self.kv(*round))),
            None => {
                proof {
                    let none = Seq::<SignedVote<Ctx>>::empty();
                    lemma_power_none(self.vals(), casts::<Ctx>(none, vote_type, NilOrVal::Nil));
                    lemma_power_none(self.vals(), voted::<Ctx>(none, vote_type));
                    if threshold is Value { lemma_power_none(self.vals(), casts::<Ctx>(none, vote_type, NilOrVal::Val(threshold->Value_0))); }
                }
                false
            },
        }
    }

    /// Return the polka certificate for the given round and value, if one has
    /// been observed.
    // [port, T1, T8]
    pub fn polka_certificate(&self, round: Round, value_id: &ValueId<Ctx>) -> (r: Option<&PolkaCertificate<Ctx>>)
        requires self.wf(),
        ensures match r {
            Some(c) => self.polka(round) == Some(*c) && c.value_id == *value_id,
            None => self.polka(round) matches Some(c) ==> c.value_id != *value_id,
        },
    {
        match self.per_round.get(&round) {
            None => None,
            Some(per_round) => match per_round.polka_certificate.as_ref() {
                Some(cert) => if cert.value_id.eq(value_id) { Some(cert) } else { None },
                None => None,
            },
        }
    }

    /// Return the commit certificate for the given round and value, if one has
    /// been recorded.
    // [port, T1, T8]
    pub fn commit_certificate(&self, round: Round, value_id: &ValueId<Ctx>) -> (r: Option<&ExtendedCommitCertificate<Ctx>>)
        requires self.wf(),
        ensures match r {
            Some(c) => self.commit_certificates.spec_get(round) == Some(*c) && c.value_id == *value_id,
            None => self.commit_certificates.spec_get(round) matches Some(c) ==> c.value_id != *value_id,
        },
    {
        match self.commit_certificate_for_round(round) {
            Some(cert) => if cert.value_id.eq(value_id) { Some(cert) } else { None },
            None => None,
        }
    }

    /// Return the commit certificate recorded for the given round, if any.
    pub fn commit_certificate_for_round(&self, round: Round) -> (r: Option<&ExtendedCommitCertificate<Ctx>>)
        requires self.wf(),
        ensures match r { Some(c) => self.commit_certificates.spec_get(round) == Some(*c), None => self.commit_certificates.spec_get(round) is None },
    { self.commit_certificates.get(&round) }

    /// Record a commit certificate received from outside the vote keeper, such
    /// as one carried by the sync protocol.
    pub fn store_commit_certificate(&mut self, certificate: ExtendedCommitCertificate<Ctx>)
        requires old(self).wf(),
        ensures
            self.wf(), *self == (VoteKeeper::<Ctx> { commit_certificates: self.commit_certificates, ..*old(self) }),
            forall|r: Round| #[trigger] self.commit_certificates.spec_get(r) == (if r == certificate.round { Some(certificate) } else { old(self).commit_certificates.spec_get(r) }),
    { self.commit_certificates.insert(certificate.round, certificate); }

    /// Return the stored vote that conflicts with `vote`: same validator, same vote type,
    /// different value, without mutating the keeper. Returns `None` if no conflict exists.
    // [port, T1, T8]
    pub fn conflicting_vote(&self, vote: &SignedVote<Ctx>) -> (r: Option<&SignedVote<Ctx>>)
        requires self.wf(),
        ensures match r {
            Some(e) => conflicts::<Ctx>(self.kv(vote.message.round), *vote)
                && *e == self.kv(vote.message.round)[idx::<Ctx>(self.kv(vote.message.round), vote.message.typ, vote.message.validator_address)],
            None => !conflicts::<Ctx>(self.kv(vote.message.round), *vote),
        },
    {
        let per_round = match self.per_round.get(&vote.message.round()) { Some(p) => p, None => { return None; } };
        let existing = match per_round.get_vote(vote.message.vote_type(), vote.message.validator_address()) { Some(e) => e, None => { return None; } };

        if !existing.message.value().eq(vote.message.value()) {
            Some(existing)
        } else {
            None
        }
    }

    /// Return whether `vote` has already been recorded as part of an equivocation pair.
    // [port, T1, T8, T9]
    pub fn has_equivocation_evidence(&self, vote: &SignedVote<Ctx>) -> (b: bool)
        requires self.wf(),
        ensures b == in_pairs(self.evidence.pairs(vote.message.validator_address), *vote),
    {
        match self.evidence.get(vote.message.validator_address()) {
            None => false,
            Some(pairs) => {
                let mut i: usize = 0;
                while i < pairs.len()
                    invariant 0 <= i <= pairs@.len(), pairs@ == self.evidence.pairs(vote.message.validator_address), forall|j: int| 0 <= j < i ==> !(same_vote((#[trigger] pairs@[j]).0, *vote) || same_vote(pairs@[j].1, *vote)),
                    decreases pairs@.len() - i,
                {
                    let (e, c) = &pairs[i];
                    if matches_vote(e, vote) || matches_vote(c, vote) {
                        assert(same_vote(pairs@[i as int].0, *vote) || same_vote(pairs@[i as int].1, *vote));
                        return true;
                    }
                    i += 1;
                }
                false
            },
        }
    }

    /// Return whether [`Self::detect_equivocation`] would record a new pair for `vote`.
    pub fn can_record_equivocation(&self, vote: &SignedVote<Ctx>) -> (b: bool)
        requires self.wf(),
        ensures b == (conflicts::<Ctx>(self.kv(vote.message.round), *vote) && !in_pairs(self.evidence.pairs(vote.message.validator_address), *vote)
            && self.evidence.pairs(vote.message.validator_address).len() < MAX_EVIDENCE_PER_VALIDATOR),
    {
        self.conflicting_vote(vote).is_some()
            && !self.has_equivocation_evidence(vote)
            && !self.evidence.is_full(vote.message.validator_address())
    }

    /// Record `vote` as equivocation evidence when it conflicts with a stored vote from the
    /// same validator, returning the conflicting pair only when it is newly recorded.
    // [port, T8]
    pub fn detect_equivocation(&mut self, vote: SignedVote<Ctx>) -> (r: Option<DoubleVote<Ctx>>)
        requires old(self).wf(),
        ensures
            self.wf(), *self == (VoteKeeper::<Ctx> { evidence: self.evidence, ..*old(self) }),
            ({
                let a = vote.message.validator_address;
                let kv = old(self).kv(vote.message.round);
                let new = conflicts::<Ctx>(kv, vote) && !in_pairs(old(self).evidence.pairs(a), vote) && old(self).evidence.pairs(a).len() < MAX_EVIDENCE_PER_VALIDATOR;
                &&& r == (if new { Some((kv[idx::<Ctx>(kv, vote.message.typ, a)], vote)) } else { None })
                &&& self.evidence.pairs(a) == (if new { old(self).evidence.pairs(a).push(r->Some_0) } else { old(self).evidence.pairs(a) })
                &&& forall|b: Ctx::Address| b != a ==> #[trigger] self.evidence.pairs(b) == old(self).evidence.pairs(b)
            }),
    {
        if !self.can_record_equivocation(&vote) {
            return None;
        }

        let existing = match self.conflicting_vote(&vote) { Some(e) => e.clone(), None => { return None; } };
        proof {
            let kv = self.kv(vote.message.round);
            lemma_idx::<Ctx>(kv, vote.message.typ, vote.message.validator_address);
            let p = self.evidence.pairs(vote.message.validator_address);
            assert(!has_pair(p, existing, vote)) by {
                assert forall|j: int| 0 <= j < p.len() implies !same_pair(#[trigger] p[j], existing, vote) by {}
            }
        }
        self.evidence.add(existing.clone(), vote.clone());

        Some((existing, vote))
    }
}

/// `v` is one of a recorded pair.
pub open spec fn in_pairs<Ctx: Context>(p: Seq<DoubleVote<Ctx>>, v: SignedVote<Ctx>) -> bool {
    exists|j: int| 0 <= j < p.len() && (same_vote((#[trigger] p[j]).0, v) || same_vote(p[j].1, v))
}

/// What the keeper answers from its prior votes and the input: what it has to say, unless it said so before or drops the vote.
pub open spec fn answer<Ctx: Context>(k: VoteKeeper<Ctx>, v: SignedVote<Ctx>, now: Round, over: bool) -> Option<Output<ValueId<Ctx>>> {
    let r = v.message.round;
    let say = says_of::<Ctx>(k.vals(), added::<Ctx>(k.kv(r), v, over), v, now);
    if member(k.vals(), v.message.validator_address) && (over || !conflicts::<Ctx>(k.kv(r), v)) && say is Some && !k.said(r, say->Some_0) { say } else { None }
}

/// The keeper after a vote: what is stored, what was said, what is kept as evidence and as a certificate.
/// `over` is whether the vote came in a certificate.
pub open spec fn vote_applied<Ctx: Context>(k: VoteKeeper<Ctx>, k_: VoteKeeper<Ctx>, v: SignedVote<Ctx>, now: Round, over: bool, out: Option<Output<ValueId<Ctx>>>) -> bool {
    let r = v.message.round;
    let a = v.message.validator_address;
    let kv = k.kv(r);
    let known = member(k.vals(), a);
    let clash = conflicts::<Ctx>(kv, v);
    // a vote that says something else than the stored one is dropped, unless it is certified
    let kept = known && (over || !clash);
    let say = says_of::<Ctx>(k.vals(), added::<Ctx>(k.kv(r), v, over), v, now);
    &&& k_.wf()
    &&& k_.validator_set == k.validator_set && k_.threshold_params == k.threshold_params && k_.commit_certificates == k.commit_certificates
    &&& forall|q: Round| q != r ==> #[trigger] k_.kv(q) == k.kv(q)
    &&& forall|q: Round, o: Output<ValueId<Ctx>>| q != r ==> #[trigger] k_.said(q, o) == k.said(q, o)
    &&& forall|q: Round| q != r ==> #[trigger] k_.polka(q) == k.polka(q)
    &&& k_.kv(r) == (if known { added::<Ctx>(kv, v, over) } else { kv })
    &&& out == answer::<Ctx>(k, v, now, over)
    &&& forall|o: Output<ValueId<Ctx>>| #[trigger] k_.said(r, o) == (k.said(r, o) || (kept && say == Some(o)))
    &&& if kept && v.message.typ == VoteType::Prevote && k.polka(r) is None && threshold_of::<Ctx>(k.vals(), k_.kv(r), v.message.typ, v.message.value) is Value {
        &&& k_.polka(r) matches Some(c)
        &&& c.height == v.message.height && c.round == r && NilOrVal::Val(c.value_id) == v.message.value
        &&& c.polka_signatures@ == k_.kv(r).filter(says::<Ctx>(VoteType::Prevote, v.message.height, r, v.message.value)).map_values(|v: SignedVote<Ctx>| polka_sig::<Ctx>(v))
    } else { k_.polka(r) == k.polka(r) }
    &&& k_.evidence.pairs(a) == (if known && clash { with_pair(k.evidence.pairs(a), kv[idx::<Ctx>(kv, v.message.typ, a)], v) } else { k.evidence.pairs(a) })
    &&& forall|b: Ctx::Address| b != a ==> #[trigger] k_.evidence.pairs(b) == k.evidence.pairs(b)
}

/// What a vote does to its round is what it does to the keeper.
proof fn lemma_vote_applied<Ctx: Context>(k: VoteKeeper<Ctx>, k_: VoteKeeper<Ctx>, p0: PerRound<Ctx>, p1: PerRound<Ctx>, v: SignedVote<Ctx>, now: Round, over: bool, out: Option<Output<ValueId<Ctx>>>)
    requires
        k.wf(), k_.per_round.wf(), k_.evidence.wf(), k_.commit_certificates == k.commit_certificates,
        k_.validator_set == k.validator_set, k_.threshold_params == k.threshold_params, member(k.vals(), v.message.validator_address),
        forall|q: Round| q != v.message.round ==> #[trigger] k_.per_round.spec_get(q) == k.per_round.spec_get(q),
        k_.per_round.spec_get(v.message.round) == Some(p1),
        p0.received_votes@ == k.kv(v.message.round), p0.polka_certificate == k.polka(v.message.round),
        forall|o: Output<ValueId<Ctx>>| #[trigger] p0.emitted_outputs.has(o) == k.said(v.message.round, o),
        p1.wf(k.vals(), v.message.round), p1.sound(k.vals(), v.message.round),
        p1.received_votes@ == added::<Ctx>(p0.received_votes@, v, over),
        over || !conflicts::<Ctx>(p0.received_votes@, v),
        ({
            let say = says_of::<Ctx>(k.vals(), p1.received_votes@, v, now);
            &&& out == (if say is Some && !p0.emitted_outputs.has(say->Some_0) { say } else { None })
            &&& forall|o: Output<ValueId<Ctx>>| #[trigger] p1.emitted_outputs.has(o) == (p0.emitted_outputs.has(o) || say == Some(o))
        }),
        if v.message.typ == VoteType::Prevote && p0.polka_certificate is None && threshold_of::<Ctx>(k.vals(), p1.received_votes@, v.message.typ, v.message.value) is Value {
            &&& p1.polka_certificate matches Some(c)
            &&& c.height == v.message.height && c.round == v.message.round && NilOrVal::Val(c.value_id) == v.message.value
            &&& c.polka_signatures@ == p1.received_votes@.filter(says::<Ctx>(VoteType::Prevote, v.message.height, v.message.round, v.message.value)).map_values(|v: SignedVote<Ctx>| polka_sig::<Ctx>(v))
        } else { p1.polka_certificate == p0.polka_certificate },
        ({
            let (kv, a) = (p0.received_votes@, v.message.validator_address);
            &&& k_.evidence.pairs(a) == (if conflicts::<Ctx>(kv, v) { with_pair(k.evidence.pairs(a), kv[idx::<Ctx>(kv, v.message.typ, a)], v) } else { k.evidence.pairs(a) })
            &&& forall|b: Ctx::Address| b != a ==> #[trigger] k_.evidence.pairs(b) == k.evidence.pairs(b)
        }),
    ensures vote_applied::<Ctx>(k, k_, v, now, over, out),
{
    lemma_rounds_kept::<Ctx>(k, k_, v.message.round);
}

/// The other rounds' entries are as they were.
proof fn lemma_rounds_kept<Ctx: Context>(k: VoteKeeper<Ctx>, k_: VoteKeeper<Ctx>, r: Round)
    requires forall|q: Round| q != r ==> #[trigger] k_.per_round.spec_get(q) == k.per_round.spec_get(q),
    ensures
        forall|q: Round| q != r ==> #[trigger] k_.kv(q) == k.kv(q),
        forall|q: Round, o: Output<ValueId<Ctx>>| q != r ==> #[trigger] k_.said(q, o) == k.said(q, o),
        forall|q: Round| q != r ==> #[trigger] k_.polka(q) == k.polka(q),
{
    assert forall|q: Round| q != r implies #[trigger] k_.kv(q) == k.kv(q) by { assert(k_.per_round.spec_get(q) == k.per_round.spec_get(q)); }
    assert forall|q: Round, o: Output<ValueId<Ctx>>| q != r implies #[trigger] k_.said(q, o) == k.said(q, o) by { assert(k_.per_round.spec_get(q) == k.per_round.spec_get(q)); }
    assert forall|q: Round| q != r implies #[trigger] k_.polka(q) == k.polka(q) by { assert(k_.per_round.spec_get(q) == k.per_round.spec_get(q)); }
}

} // verus!
