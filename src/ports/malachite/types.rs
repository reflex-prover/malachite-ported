//! core-types: the application's types, rounds, votes, proposals, thresholds, timeouts and certificates.
use vstd::prelude::*;
use crate::protocol::Tendermint::types as t;

verus! {

// ---------------------------------------------------------------
// The application's types
// ---------------------------------------------------------------

/// What the core asks of every type the application brings: `Clone` gives an equal value and `==` decides equality.
/// [port, T1] stands for upstream's `Clone + Eq + Ord` bounds.
pub trait Leaf: Sized {
    fn clone(&self) -> (r: Self)
        ensures r == *self;

    fn eq(&self, other: &Self) -> (b: bool)
        ensures b == (*self == *other);
}

pub trait Height: Leaf {
    spec fn below(&self, other: &Self) -> bool;

    /// Upstream's `ZERO`.
    fn zero() -> (r: Self);

    /// Upstream's `<`.
    fn lt(&self, other: &Self) -> (b: bool)
        ensures b == self.below(other);
}

pub trait Value: Leaf {
    // [port, T1]
    type Id: Leaf;

    spec fn spec_id(&self) -> Self::Id;

    fn id(&self) -> (r: Self::Id)
        ensures r == self.spec_id();
}

pub type VotingPower = u64;

/// [port, T2] upstream's `Validator` trait, as the two fields the core reads.
pub struct Validator<A> {
    pub address: A,
    pub voting_power: VotingPower,
}

impl<A> Validator<A> {
    // [port, T2]
    pub fn address(&self) -> (r: &A)
        ensures *r == self.address,
    { &self.address }

    // [port, T2]
    pub fn voting_power(&self) -> (r: VotingPower)
        ensures r == self.voting_power,
    { self.voting_power }
}

/// The validators and their voting power, as the specification reads them.
pub open spec fn powers<A>(vals: Seq<Validator<A>>) -> Seq<(A, nat)> {
    vals.map_values(|v: Validator<A>| (v.address, v.voting_power as nat))
}

pub trait ValidatorSet<A: Leaf>: Leaf {
    spec fn vals(&self) -> Seq<Validator<A>>;

    /// No address is there twice, and the total fits.
    proof fn law(&self)
        ensures
            forall|i: int, j: int| 0 <= i < j < self.vals().len() ==> self.vals()[i].address != self.vals()[j].address,
            t::total(powers(self.vals())) <= u64::MAX;

    fn count(&self) -> (r: usize)
        ensures r == self.vals().len(), r <= usize::MAX / 2;

    fn total_voting_power(&self) -> (r: VotingPower)
        ensures r == t::total(powers(self.vals()));

    fn get_by_address(&self, address: &A) -> (r: Option<&Validator<A>>)
        ensures match r {
            Some(v) => v.address == *address && self.vals().contains(*v),
            None => forall|i: int| 0 <= i < self.vals().len() ==> (#[trigger] self.vals()[i]).address != *address,
        };
}

pub trait Context: Sized {
    // [port, T1]
    type Address: Leaf;
    type Height: Height;
    type Value: Value;
    // [port, T1]
    type Extension: Leaf;
    // [port, T1]
    type Signature: Leaf;
    // [port, T2]
    type ValidatorSet: ValidatorSet<Self::Address>;
}

pub type ValueId<Ctx> = <<Ctx as Context>::Value as Value>::Id;

// ---------------------------------------------------------------
// Rounds
// ---------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum Round {
    /// No round, ie. `-1`
    Nil,
    /// Some round `r` where `r >= 0`
    Some(u32),
}

/// The paper's round: `Nil` is -1.
pub open spec fn rv(r: Round) -> int {
    match r { Round::Nil => -1, Round::Some(r) => r as int }
}

impl Round {
    pub const fn new(round: u32) -> (r: Self)
        ensures r == Round::Some(round),
    { Self::Some(round) }

    pub fn as_i64(&self) -> (r: i64)
        ensures r == rv(*self),
    {
        match self {
            Round::Nil => -1,
            Round::Some(r) => i64::from(*r),
        }
    }

    pub fn is_defined(&self) -> (b: bool)
        ensures b == (rv(*self) >= 0),
    { matches!(self, Round::Some(_)) }

    pub fn is_nil(&self) -> (b: bool)
        ensures b == (*self == Round::Nil),
    { matches!(self, Round::Nil) }

    // [port, T9]
    pub fn increment(&self) -> (r: Round)
        requires rv(*self) < u32::MAX,
        ensures rv(r) == rv(*self) + 1,
    {
        match self {
            Round::Nil => Round::new(0),
            Round::Some(r) => Round::new(*r + 1),
        }
    }

    /// Upstream's `Ord`, which compares `as_i64`.
    // [port, T9]
    pub fn lt(&self, other: &Round) -> (b: bool)
        ensures b == (rv(*self) < rv(*other)),
    { self.as_i64() < other.as_i64() }

    // [port, T9]
    pub fn le(&self, other: &Round) -> (b: bool)
        ensures b == (rv(*self) <= rv(*other)),
    { self.as_i64() <= other.as_i64() }
}

impl Leaf for Round {
    // [port, T9]
    fn clone(&self) -> (r: Self) { *self }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) { *self == *other }
}

// ---------------------------------------------------------------
// Values, votes, proposals
// ---------------------------------------------------------------

pub enum NilOrVal<V> {
    Nil,
    Val(V),
}

impl<V: Leaf> Leaf for NilOrVal<V> {
    // [port, T9]
    fn clone(&self) -> (r: Self) {
        match self { NilOrVal::Nil => NilOrVal::Nil, NilOrVal::Val(v) => NilOrVal::Val(v.clone()) }
    }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) {
        match (self, other) {
            (NilOrVal::Nil, NilOrVal::Nil) => true,
            (NilOrVal::Val(a), NilOrVal::Val(b)) => a.eq(b),
            _ => false,
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum VoteType { Prevote, Precommit }

/// A message and its signature.
pub struct SignedMessage<Ctx: Context, Msg> {
    pub message: Msg,
    pub signature: Ctx::Signature,
}

impl<Ctx: Context, Msg> SignedMessage<Ctx, Msg> {
    // [port, T2]
    pub fn new(message: Msg, signature: Ctx::Signature) -> (r: Self)
        ensures r.message == message, r.signature == signature,
    { Self { message, signature } }
}

impl<Ctx: Context, Msg: Leaf> Leaf for SignedMessage<Ctx, Msg> {
    // [port, T9]
    fn clone(&self) -> (r: Self) { SignedMessage { message: self.message.clone(), signature: self.signature.clone() } }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) { self.message.eq(&other.message) && self.signature.eq(&other.signature) }
}

pub type SignedExtension<Ctx> = SignedMessage<Ctx, <Ctx as Context>::Extension>;

impl<T: Leaf> Leaf for Option<T> {
    // [port, T9]
    fn clone(&self) -> (r: Self) { match self { Some(x) => Some(x.clone()), None => None } }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) {
        match (self, other) { (None, None) => true, (Some(a), Some(b)) => a.eq(b), _ => false }
    }
}

/// [port, T2] upstream's `Vote` trait, as the struct whose fields its accessors return.
pub struct Vote<Ctx: Context> {
    pub typ: VoteType,
    pub height: Ctx::Height,
    pub round: Round,
    pub value: NilOrVal<ValueId<Ctx>>,
    pub validator_address: Ctx::Address,
    pub extension: Option<SignedExtension<Ctx>>,
}

impl<Ctx: Context> Leaf for Vote<Ctx> {
    // [port, T9]
    fn clone(&self) -> (r: Self) {
        Vote { typ: self.typ, height: self.height.clone(), round: self.round, value: self.value.clone(),
            validator_address: self.validator_address.clone(), extension: self.extension.clone() }
    }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) {
        self.typ == other.typ && self.height.eq(&other.height) && self.round == other.round && self.value.eq(&other.value)
            && self.validator_address.eq(&other.validator_address) && self.extension.eq(&other.extension)
    }
}

impl<Ctx: Context> Vote<Ctx> {
    // [port, T2]
    pub fn height(&self) -> (r: &Ctx::Height) ensures *r == self.height { &self.height }
    // [port, T2]
    pub fn round(&self) -> (r: Round) ensures r == self.round { self.round }
    // [port, T2]
    pub fn value(&self) -> (r: &NilOrVal<ValueId<Ctx>>) ensures *r == self.value { &self.value }
    // [port, T2]
    pub fn vote_type(&self) -> (r: VoteType) ensures r == self.typ { self.typ }
    // [port, T2]
    pub fn validator_address(&self) -> (r: &Ctx::Address) ensures *r == self.validator_address { &self.validator_address }
    // [port, T2]
    pub fn extension(&self) -> (r: Option<&SignedExtension<Ctx>>)
        ensures match r { Some(e) => self.extension == Some(*e), None => self.extension is None },
    { self.extension.as_ref() }
    // [port, T2]
    pub fn extend(self, extension: SignedExtension<Ctx>) -> (r: Self)
        ensures r == (Vote::<Ctx> { extension: Some(extension), ..self }),
    { Self { extension: Some(extension), ..self } }
}

/// `Context::new_prevote`: the application builds the vote it is asked for.
// [port, T2]
pub fn new_prevote<Ctx: Context>(ctx: &Ctx, height: Ctx::Height, round: Round, value: NilOrVal<ValueId<Ctx>>, address: Ctx::Address) -> (r: Vote<Ctx>)
    ensures r == (Vote::<Ctx> { typ: VoteType::Prevote, height, round, value, validator_address: address, extension: None }),
{ Vote { typ: VoteType::Prevote, height, round, value, validator_address: address, extension: None } }

/// `Context::new_precommit`.
// [port, T2]
pub fn new_precommit<Ctx: Context>(ctx: &Ctx, height: Ctx::Height, round: Round, value: NilOrVal<ValueId<Ctx>>, address: Ctx::Address) -> (r: Vote<Ctx>)
    ensures r == (Vote::<Ctx> { typ: VoteType::Precommit, height, round, value, validator_address: address, extension: None }),
{ Vote { typ: VoteType::Precommit, height, round, value, validator_address: address, extension: None } }

/// [port, T2] upstream's `Proposal` trait, as the struct whose fields its accessors return.
pub struct Proposal<Ctx: Context> {
    pub height: Ctx::Height,
    pub round: Round,
    pub value: Ctx::Value,
    pub pol_round: Round,
    pub validator_address: Ctx::Address,
}

impl<Ctx: Context> Leaf for Proposal<Ctx> {
    // [port, T9]
    fn clone(&self) -> (r: Self) {
        Proposal { height: self.height.clone(), round: self.round, value: self.value.clone(), pol_round: self.pol_round,
            validator_address: self.validator_address.clone() }
    }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) {
        self.height.eq(&other.height) && self.round == other.round && self.value.eq(&other.value) && self.pol_round == other.pol_round
            && self.validator_address.eq(&other.validator_address)
    }
}

impl<Ctx: Context> Proposal<Ctx> {
    // [port, T2]
    pub fn height(&self) -> (r: &Ctx::Height) ensures *r == self.height { &self.height }
    // [port, T2]
    pub fn round(&self) -> (r: Round) ensures r == self.round { self.round }
    // [port, T2]
    pub fn value(&self) -> (r: &Ctx::Value) ensures *r == self.value { &self.value }
    // [port, T2]
    pub fn pol_round(&self) -> (r: Round) ensures r == self.pol_round { self.pol_round }
    // [port, T2]
    pub fn validator_address(&self) -> (r: &Ctx::Address) ensures *r == self.validator_address { &self.validator_address }
}

/// `Context::new_proposal`.
// [port, T2]
pub fn new_proposal<Ctx: Context>(ctx: &Ctx, height: Ctx::Height, round: Round, value: Ctx::Value, pol_round: Round, address: Ctx::Address) -> (r: Proposal<Ctx>)
    ensures r == (Proposal::<Ctx> { height, round, value, pol_round, validator_address: address }),
{ Proposal { height, round, value, pol_round, validator_address: address } }

pub type SignedVote<Ctx> = SignedMessage<Ctx, Vote<Ctx>>;
pub type SignedProposal<Ctx> = SignedMessage<Ctx, Proposal<Ctx>>;
/// Two different votes of one validator, of the same type and round.
pub type DoubleVote<Ctx> = (SignedVote<Ctx>, SignedVote<Ctx>);
/// Two different proposals of one validator for one round.
pub type DoubleProposal<Ctx> = (SignedProposal<Ctx>, SignedProposal<Ctx>);

/// Whether the application finds a proposal's value valid.
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum Validity { Valid, Invalid }

impl Validity {
    pub fn is_valid(self) -> (b: bool)
        ensures b == (self == Validity::Valid),
    { self == Validity::Valid }
}

// ---------------------------------------------------------------
// Thresholds
// ---------------------------------------------------------------

pub enum Threshold<Id> {
    /// No quorum has been reached yet
    Unreached,
    /// Quorum of votes but not for the same value
    Any,
    /// Quorum of votes for nil
    Nil,
    /// Quorum (+2/3) of votes for a value
    Value(Id),
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct ThresholdParam {
    pub numerator: u64,
    pub denominator: u64,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct ThresholdParams {
    /// Threshold for a quorum (default: 2f+1)
    pub quorum: ThresholdParam,
    /// Threshold for the minimum number of honest nodes (default: f+1)
    pub honest: ThresholdParam,
}

/// Upstream's `Default`: 2f + 1 and f + 1.
pub open spec fn standard(p: ThresholdParams) -> bool {
    &&& p.quorum == ThresholdParam { numerator: 2, denominator: 3 }
    &&& p.honest == ThresholdParam { numerator: 1, denominator: 3 }
}

impl ThresholdParams {
    // [port, T9]
    pub fn default() -> (r: Self)
        ensures standard(r),
    { Self { quorum: ThresholdParam::new(2, 3), honest: ThresholdParam::new(1, 3) } }
}

/// `weight / total > numerator / denominator`, over the integers.
pub open spec fn met(p: ThresholdParam, weight: int, total: int) -> bool {
    weight * p.denominator > total * p.numerator
}

impl ThresholdParam {
    pub const fn new(numerator: u64, denominator: u64) -> (r: Self)
        ensures r.numerator == numerator, r.denominator == denominator,
    { Self { numerator, denominator } }

    /// Check whether the threshold is met: `weight` is strictly more than `numerator / denominator` of `total`,
    /// exactly, for all values.
    // [port, T8]
    pub fn is_met(&self, weight: VotingPower, total: VotingPower) -> (b: bool)
        ensures b == met(*self, weight as int, total as int),
    {
        // Compute in u128 so the cross-product cannot overflow for any u64 inputs.
        proof {
            assert(weight * self.denominator <= u64::MAX * u64::MAX) by (nonlinear_arith)
                requires weight <= u64::MAX, self.denominator <= u64::MAX;
            assert(total * self.numerator <= u64::MAX * u64::MAX) by (nonlinear_arith)
                requires total <= u64::MAX, self.numerator <= u64::MAX;
            assert(u64::MAX * u64::MAX < u128::MAX) by (compute);
        }
        let lhs = weight as u128 * self.denominator as u128;
        let rhs = total as u128 * self.numerator as u128;
        lhs > rhs
    }

    /// Return the minimum expected weight to meet the threshold when applied to the given total.
    // [port, T8, T11]
    pub fn min_expected(&self, total: VotingPower) -> (r: VotingPower)
        requires self.denominator > 0,
        ensures
            r < u64::MAX || self.numerator < self.denominator ==> met(*self, r as int, total as int) && !met(*self, r - 1, total as int),
            r == u64::MAX ==> forall|w: int| 0 <= w < u64::MAX ==> !#[trigger] met(*self, w, total as int),
    {
        let n = self.numerator as u128;
        let d = self.denominator as u128;
        proof {
            assert(total * self.numerator <= u64::MAX * u64::MAX) by (nonlinear_arith)
                requires total <= u64::MAX, self.numerator <= u64::MAX;
            assert(u64::MAX * u64::MAX < u128::MAX - 1) by (compute);
        }
        let prod = total as u128 * n;
        proof {
            assert(prod / d <= prod) by (nonlinear_arith) requires d > 0, prod >= 0;
        }
        let min = prod / d + 1;
        proof {
            let p = prod as int;
            let q = (prod / d) as int;
            let di = d as int;
            assert(q * di <= p < (q + 1) * di) by (nonlinear_arith) requires q == p / di, di > 0, p >= 0;
            assert forall|w: int| w <= q implies !#[trigger] met(*self, w, total as int) by {
                assert(w * di <= q * di) by (nonlinear_arith) requires w <= q, di > 0;
            }
            assert(met(*self, q + 1, total as int));
            if self.numerator < self.denominator {
                assert(q <= total) by (nonlinear_arith)
                    requires q * di <= p, p == total * self.numerator, self.numerator < di, di > 0, total >= 0, q >= 0;
                assert(total > 0 ==> q < total) by (nonlinear_arith)
                    requires q * di <= p, p == total * self.numerator, self.numerator < di, di > 0, total >= 0, q >= 0;
            }
        }
        if min > u64::MAX as u128 { u64::MAX } else { min as u64 }
    }
}

// ---------------------------------------------------------------
// Timeouts
// ---------------------------------------------------------------

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum TimeoutKind {
    Propose,
    Prevote,
    Precommit,
    Rebroadcast,
    /// [port, T3] the duration, in nanoseconds
    FinalizeHeight(u128),
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct Timeout {
    pub kind: TimeoutKind,
    pub round: Round,
}

// ---------------------------------------------------------------
// Certificates
// ---------------------------------------------------------------

impl<Ctx: Context> CommitSignature<Ctx> {
    // [port, T1]
    pub fn new(address: Ctx::Address, signature: Ctx::Signature) -> (r: Self)
        ensures r == (CommitSignature::<Ctx> { address, signature }),
    { Self { address, signature } }
}

pub struct CommitSignature<Ctx: Context> {
    pub address: Ctx::Address,
    pub signature: Ctx::Signature,
}

/// 2f+1 precommits for a value, without vote extensions.
pub struct CommitCertificate<Ctx: Context> {
    pub height: Ctx::Height,
    pub round: Round,
    pub value_id: ValueId<Ctx>,
    pub commit_signatures: Vec<CommitSignature<Ctx>>,
}

impl<Ctx: Context> ExtendedCommitSignature<Ctx> {
    // [port, T1]
    pub fn new(address: Ctx::Address, signature: Ctx::Signature, extension: Option<SignedExtension<Ctx>>) -> (r: Self)
        ensures r == (ExtendedCommitSignature::<Ctx> { address, signature, extension }),
    { Self { address, signature, extension } }
}

pub struct ExtendedCommitSignature<Ctx: Context> {
    pub address: Ctx::Address,
    pub signature: Ctx::Signature,
    pub extension: Option<SignedExtension<Ctx>>,
}

/// 2f+1 precommits for a value.
pub struct ExtendedCommitCertificate<Ctx: Context> {
    pub height: Ctx::Height,
    pub round: Round,
    pub value_id: ValueId<Ctx>,
    pub commit_signatures: Vec<ExtendedCommitSignature<Ctx>>,
}

impl<Ctx: Context> ExtendedCommitCertificate<Ctx> {
    /// The precommits the certificate is composed of, each with its extension.
    pub open spec fn spec_votes(&self) -> Seq<SignedVote<Ctx>> {
        self.commit_signatures@.map_values(|s: ExtendedCommitSignature<Ctx>| SignedMessage {
            message: Vote { typ: VoteType::Precommit, height: self.height, round: self.round, value: NilOrVal::Val(self.value_id), validator_address: s.address, extension: s.extension },
            signature: s.signature,
        })
    }
}

/// The certificate without the extensions.
pub open spec fn trimmed<Ctx: Context>(c: ExtendedCommitCertificate<Ctx>, r: CommitCertificate<Ctx>) -> bool {
    &&& r.height == c.height && r.round == c.round && r.value_id == c.value_id
    &&& r.commit_signatures@ == c.commit_signatures@.map_values(|s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: s.signature })
}

impl<Ctx: Context> ExtendedCommitCertificate<Ctx> {
    // [port, T1, T8, T9]
    pub fn trim_vote_extensions(&self) -> (r: CommitCertificate<Ctx>)
        ensures trimmed::<Ctx>(*self, r),
    {
        let mut sigs: Vec<CommitSignature<Ctx>> = Vec::new();
        let mut i: usize = 0;
        let ghost f = |s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: s.signature };
        while i < self.commit_signatures.len()
            invariant
                0 <= i <= self.commit_signatures@.len(),
                f == (|s: ExtendedCommitSignature<Ctx>| CommitSignature::<Ctx> { address: s.address, signature: s.signature }),
                sigs@ == self.commit_signatures@.take(i as int).map_values(f),
            decreases self.commit_signatures@.len() - i,
        {
            let s = &self.commit_signatures[i];
            sigs.push(CommitSignature::new(s.address.clone(), s.signature.clone()));
            i += 1;
            assert(sigs@ =~= self.commit_signatures@.take(i as int).map_values(f));
        }
        assert(self.commit_signatures@.take(i as int) =~= self.commit_signatures@);
        CommitCertificate { height: self.height.clone(), round: self.round, value_id: self.value_id.clone(), commit_signatures: sigs }
    }
}

impl<Ctx: Context> PolkaSignature<Ctx> {
    // [port, T1]
    pub fn new(address: Ctx::Address, signature: Ctx::Signature) -> (r: Self)
        ensures r == (PolkaSignature::<Ctx> { address, signature }),
    { Self { address, signature } }
}

pub struct PolkaSignature<Ctx: Context> {
    pub address: Ctx::Address,
    pub signature: Ctx::Signature,
}

/// 2f+1 prevotes for a value.
pub struct PolkaCertificate<Ctx: Context> {
    pub height: Ctx::Height,
    pub round: Round,
    pub value_id: ValueId<Ctx>,
    pub polka_signatures: Vec<PolkaSignature<Ctx>>,
}

/// The vote a polka certificate's signature is of.
pub open spec fn polka_vote<Ctx: Context>(h: Ctx::Height, r: Round, id: ValueId<Ctx>, s: PolkaSignature<Ctx>) -> SignedVote<Ctx> {
    SignedMessage {
        message: Vote { typ: VoteType::Prevote, height: h, round: r, value: NilOrVal::Val(id), validator_address: s.address, extension: None },
        signature: s.signature,
    }
}

/// The signature a polka certificate keeps of a vote.
pub open spec fn polka_sig<Ctx: Context>(v: SignedVote<Ctx>) -> PolkaSignature<Ctx> {
    PolkaSignature { address: v.message.validator_address, signature: v.signature }
}

/// The votes of `votes` that say `(k, h, r, id)`.
pub open spec fn says<Ctx: Context>(k: VoteType, h: Ctx::Height, r: Round, id: NilOrVal<ValueId<Ctx>>) -> spec_fn(SignedVote<Ctx>) -> bool {
    |v: SignedVote<Ctx>| v.message.typ == k && v.message.height == h && v.message.round == r && v.message.value == id
}

impl<Ctx: Context> PolkaCertificate<Ctx> {
    // [port, T1, T8, T9]
    pub fn new(height: Ctx::Height, round: Round, value_id: ValueId<Ctx>, votes: Vec<SignedVote<Ctx>>) -> (r: Self)
        ensures
            r.height == height, r.round == round, r.value_id == value_id,
            r.polka_signatures@ == votes@.filter(says::<Ctx>(VoteType::Prevote, height, round, NilOrVal::Val(value_id))).map_values(|v: SignedVote<Ctx>| polka_sig::<Ctx>(v)),
    {
        let ghost p = says::<Ctx>(VoteType::Prevote, height, round, NilOrVal::Val(value_id));
        let ghost f = |v: SignedVote<Ctx>| polka_sig::<Ctx>(v);
        let mut sigs: Vec<PolkaSignature<Ctx>> = Vec::new();
        let mut i: usize = 0;
        while i < votes.len()
            invariant
                0 <= i <= votes@.len(),
                p == says::<Ctx>(VoteType::Prevote, height, round, NilOrVal::Val(value_id)),
                f == (|v: SignedVote<Ctx>| polka_sig::<Ctx>(v)),
                sigs@ == votes@.take(i as int).filter(p).map_values(f),
            decreases votes@.len() - i,
        {
            let vote = &votes[i];
            let same = match vote.message.value() { NilOrVal::Val(id) => id.eq(&value_id), NilOrVal::Nil => false };
            proof {
                assert(votes@.take(i + 1).drop_last() =~= votes@.take(i as int));
                assert(votes@.take(i + 1).last() == votes@[i as int]);
                reveal(Seq::filter);
            }
            if same && vote.message.vote_type() == VoteType::Prevote && vote.message.round() == round && vote.message.height().eq(&height) {
                sigs.push(PolkaSignature::new(vote.message.validator_address().clone(), vote.signature.clone()));
                assert(sigs@ =~= votes@.take(i + 1).filter(p).map_values(f));
            }
            i += 1;
        }
        assert(votes@.take(i as int) =~= votes@);
        Self { height, round, value_id, polka_signatures: sigs }
    }

    /// The prevotes the certificate is composed of.
    pub open spec fn spec_votes(&self) -> Seq<SignedVote<Ctx>> {
        self.polka_signatures@.map_values(|s: PolkaSignature<Ctx>| polka_vote::<Ctx>(self.height, self.round, self.value_id, s))
    }

    /// Reconstruct the signed prevotes this certificate is composed of.
    /// [port, T9] a vector, where upstream returns an iterator
    // [port, T1, T2, T8]
    pub fn votes(&self, ctx: &Ctx) -> (r: Vec<SignedVote<Ctx>>)
        ensures r@ == self.spec_votes(),
    {
        let mut out: Vec<SignedVote<Ctx>> = Vec::new();
        let mut i: usize = 0;
        while i < self.polka_signatures.len()
            invariant 0 <= i <= self.polka_signatures@.len(), out@ == self.spec_votes().take(i as int),
            decreases self.polka_signatures@.len() - i,
        {
            let polka_signature = &self.polka_signatures[i];
            let vote = new_prevote(ctx, self.height.clone(), self.round, NilOrVal::Val(self.value_id.clone()), polka_signature.address.clone());
            out.push(SignedMessage::new(vote, polka_signature.signature.clone()));
            i += 1;
            assert(out@ =~= self.spec_votes().take(i as int));
        }
        assert(self.spec_votes().take(i as int) =~= self.spec_votes());
        out
    }
}

pub struct RoundSignature<Ctx: Context> {
    pub vote_type: VoteType,
    pub value_id: NilOrVal<ValueId<Ctx>>,
    pub address: Ctx::Address,
    pub signature: Ctx::Signature,
}

impl<Ctx: Context> RoundSignature<Ctx> {
    // [port, T2]
    pub fn new(vote_type: VoteType, value_id: NilOrVal<ValueId<Ctx>>, address: Ctx::Address, signature: Ctx::Signature) -> (r: Self)
        ensures r == (RoundSignature::<Ctx> { vote_type, value_id, address, signature }),
    { Self { vote_type, value_id, address, signature } }
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum RoundCertificateType {
    /// f+1 votes from a round
    Skip,
    /// 2f+1 precommits of a round
    Precommit,
}

pub struct RoundCertificate<Ctx: Context> {
    pub height: Ctx::Height,
    pub round: Round,
    pub cert_type: RoundCertificateType,
    pub round_signatures: Vec<RoundSignature<Ctx>>,
}

/// A round certificate, and the round it lets its holder enter.
pub struct EnterRoundCertificate<Ctx: Context> {
    pub certificate: RoundCertificate<Ctx>,
    pub enter_round: Round,
}

/// The signature a round certificate keeps of a vote.
pub open spec fn round_sig<Ctx: Context>(v: SignedVote<Ctx>) -> RoundSignature<Ctx> {
    RoundSignature { vote_type: v.message.typ, value_id: v.message.value, address: v.message.validator_address, signature: v.signature }
}

impl<Ctx: Context> RoundCertificate<Ctx> {
    // [port, T1, T8, T9]
    pub fn new_from_votes(height: Ctx::Height, round: Round, cert_type: RoundCertificateType, votes: Vec<SignedVote<Ctx>>) -> (r: Self)
        ensures
            r.height == height, r.round == round, r.cert_type == cert_type,
            r.round_signatures@ == votes@.map_values(|v: SignedVote<Ctx>| round_sig::<Ctx>(v)),
    {
        let ghost f = |v: SignedVote<Ctx>| round_sig::<Ctx>(v);
        let mut sigs: Vec<RoundSignature<Ctx>> = Vec::new();
        let mut i: usize = 0;
        while i < votes.len()
            invariant 0 <= i <= votes@.len(), f == (|v: SignedVote<Ctx>| round_sig::<Ctx>(v)), sigs@ == votes@.take(i as int).map_values(f),
            decreases votes@.len() - i,
        {
            let v = &votes[i];
            sigs.push(RoundSignature::new(v.message.vote_type(), v.message.value().clone(), v.message.validator_address().clone(), v.signature.clone()));
            i += 1;
            assert(sigs@ =~= votes@.take(i as int).map_values(f));
        }
        assert(votes@.take(i as int) =~= votes@);
        RoundCertificate { height, round, cert_type, round_signatures: sigs }
    }
}

impl<Ctx: Context> EnterRoundCertificate<Ctx> {
    pub fn new_from_votes(height: Ctx::Height, enter_round: Round, round: Round, cert_type: RoundCertificateType, votes: Vec<SignedVote<Ctx>>) -> (r: Self)
        ensures
            r.enter_round == enter_round, r.certificate.height == height, r.certificate.round == round, r.certificate.cert_type == cert_type,
            r.certificate.round_signatures@ == votes@.map_values(|v: SignedVote<Ctx>| round_sig::<Ctx>(v)),
    {
        Self { certificate: RoundCertificate::new_from_votes(height, round, cert_type, votes), enter_round }
    }

    // [port, T1, T8, T9]
    pub fn from_commit_certificate(certificate: &CommitCertificate<Ctx>, cert_type: RoundCertificateType, enter_round: Round) -> (r: Self)
        ensures
            r.enter_round == enter_round, r.certificate.height == certificate.height, r.certificate.round == certificate.round, r.certificate.cert_type == cert_type,
            r.certificate.round_signatures@ == certificate.commit_signatures@.map_values(|s: CommitSignature<Ctx>|
                RoundSignature::<Ctx> { vote_type: VoteType::Precommit, value_id: NilOrVal::Val(certificate.value_id), address: s.address, signature: s.signature }),
    {
        let ghost f = |s: CommitSignature<Ctx>|
            RoundSignature::<Ctx> { vote_type: VoteType::Precommit, value_id: NilOrVal::Val(certificate.value_id), address: s.address, signature: s.signature };
        let mut sigs: Vec<RoundSignature<Ctx>> = Vec::new();
        let mut i: usize = 0;
        while i < certificate.commit_signatures.len()
            invariant 0 <= i <= certificate.commit_signatures@.len(),
                f == (|s: CommitSignature<Ctx>| RoundSignature::<Ctx> { vote_type: VoteType::Precommit, value_id: NilOrVal::Val(certificate.value_id), address: s.address, signature: s.signature }),
                sigs@ == certificate.commit_signatures@.take(i as int).map_values(f),
            decreases certificate.commit_signatures@.len() - i,
        {
            let cs = &certificate.commit_signatures[i];
            sigs.push(RoundSignature::new(VoteType::Precommit, NilOrVal::Val(certificate.value_id.clone()), cs.address.clone(), cs.signature.clone()));
            i += 1;
            assert(sigs@ =~= certificate.commit_signatures@.take(i as int).map_values(f));
        }
        assert(certificate.commit_signatures@.take(i as int) =~= certificate.commit_signatures@);
        Self {
            certificate: RoundCertificate { height: certificate.height.clone(), round: certificate.round, cert_type, round_signatures: sigs },
            enter_round,
        }
    }
}

// ---------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------

/// [port, T4] `core::mem::replace` (and, with a default, `take`), from `swap`.
pub fn replace<T>(dst: &mut T, src: T) -> (r: T)
    ensures r == *old(dst), *dst == src,
{
    let mut x = src;
    core::mem::swap(dst, &mut x);
    x
}

// [port, T9]
pub fn clone_vec<T: Leaf>(v: &Vec<T>) -> (r: Vec<T>)
    ensures r@ == v@,
{
    let mut out: Vec<T> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(), out@ == v@.take(i as int),
        decreases v@.len() - i,
    {
        out.push(v[i].clone());
        i += 1;
        assert(out@ =~= v@.take(i as int));
    }
    assert(v@.take(i as int) =~= v@);
    out
}

} // verus!
