// Upstream's `Context`, implemented with plain numbers: the application under the tests. Feature `v06`: the traits of 0.6.
use malachitebft_core_types as ut;
pub use ut::{NilOrVal, Round, Validity, VoteType};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct N(pub u64);
impl std::fmt::Display for N { fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "{}", self.0) } }
impl ut::Address for N {}
impl ut::Height for N {
    const ZERO: Self = N(0);
    const INITIAL: Self = N(1);
    fn increment_by(&self, n: u64) -> Self { N(self.0 + n) }
    fn decrement_by(&self, n: u64) -> Option<Self> { self.0.checked_sub(n).map(N) }
    fn as_u64(&self) -> u64 { self.0 }
}

/// A value is more than its id, so a mix-up of the two shows.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Val { pub id: u64, pub body: u64 }
impl ut::Value for Val { type Id = u64; fn id(&self) -> u64 { self.id } }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Part;
impl ut::ProposalPart<Ctx> for Part { fn is_first(&self) -> bool { true } fn is_last(&self) -> bool { true } }

#[cfg(not(feature = "v06"))]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Times;
#[cfg(not(feature = "v06"))]
impl ut::Timeouts<Ctx> for Times { fn duration_for(&self, _: ut::Timeout) -> std::time::Duration { std::time::Duration::ZERO } }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ext(pub u64);
impl ut::Extension for Ext { fn size_bytes(&self) -> usize { 8 } }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scheme;
impl ut::SigningScheme for Scheme {
    type DecodingError = String;
    type Signature = u64;
    type PublicKey = ();
    type PrivateKey = ();
    fn decode_signature(_: &[u8]) -> Result<u64, String> { unreachable!() }
    fn encode_signature(s: &u64) -> Vec<u8> { s.to_be_bytes().to_vec() }
    #[cfg(not(feature = "v06"))]
    fn decode_public_key(_: &[u8]) -> Result<(), String> { Ok(()) }
    #[cfg(not(feature = "v06"))]
    fn encode_public_key(_: &()) -> Vec<u8> { vec![] }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Proposal { pub height: N, pub round: Round, pub value: Val, pub pol: Round, pub from: N }
impl ut::Proposal<Ctx> for Proposal {
    fn height(&self) -> N { self.height }
    fn round(&self) -> Round { self.round }
    fn value(&self) -> &Val { &self.value }
    fn take_value(self) -> Val { self.value }
    fn pol_round(&self) -> Round { self.pol }
    fn validator_address(&self) -> &N { &self.from }
}

#[derive(Clone, Debug, Eq)]
pub struct Vote { pub typ: VoteType, pub height: N, pub round: Round, pub value: NilOrVal<u64>, pub from: N, pub ext: Option<ut::SignedExtension<Ctx>> }
// Vote::eq ignores the application extension. SignedMessage still compares
// the outer signature. The differential uses additional payload comparisons.
impl PartialEq for Vote {
    fn eq(&self, other: &Self) -> bool {
        (self.typ, self.height, self.round, &self.value, self.from)
            == (other.typ, other.height, other.round, &other.value, other.from)
    }
}
impl ut::Vote<Ctx> for Vote {
    fn height(&self) -> N { self.height }
    fn round(&self) -> Round { self.round }
    fn value(&self) -> &NilOrVal<u64> { &self.value }
    fn take_value(self) -> NilOrVal<u64> { self.value }
    fn vote_type(&self) -> VoteType { self.typ }
    fn validator_address(&self) -> &N { &self.from }
    fn extension(&self) -> Option<&ut::SignedExtension<Ctx>> { self.ext.as_ref() }
    fn take_extension(&mut self) -> Option<ut::SignedExtension<Ctx>> { self.ext.take() }
    fn extend(self, e: ut::SignedExtension<Ctx>) -> Self { Vote { ext: Some(e), ..self } }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Validator { pub address: N, pub power: u64 }
impl ut::Validator<Ctx> for Validator {
    fn address(&self) -> &N { &self.address }
    fn public_key(&self) -> &() { &() }
    fn voting_power(&self) -> u64 { self.power }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Set(pub Vec<Validator>);
impl ut::ValidatorSet<Ctx> for Set {
    fn count(&self) -> usize { self.0.len() }
    fn total_voting_power(&self) -> u64 { self.0.iter().map(|v| v.power).sum() }
    fn get_by_address(&self, a: &N) -> Option<&Validator> { self.0.iter().find(|v| v.address == *a) }
    fn get_by_index(&self, i: usize) -> Option<&Validator> { self.0.get(i) }
}

#[derive(Clone, Debug)]
pub struct Ctx;
impl ut::Context for Ctx {
    type Address = N;
    type Height = N;
    type ProposalPart = Part;
    type Proposal = Proposal;
    type Validator = Validator;
    type ValidatorSet = Set;
    #[cfg(not(feature = "v06"))]
    type Timeouts = Times;
    type Value = Val;
    type Vote = Vote;
    type Extension = Ext;
    type SigningScheme = Scheme;
    fn select_proposer<'a>(&self, set: &'a Set, _: N, r: Round) -> &'a Validator { &set.0[r.as_u32().unwrap() as usize % set.0.len()] }
    fn new_proposal(&self, height: N, round: Round, value: Val, pol: Round, from: N) -> Proposal { Proposal { height, round, value, pol, from } }
    fn new_prevote(&self, height: N, round: Round, value: NilOrVal<u64>, from: N) -> Vote { Vote { typ: VoteType::Prevote, height, round, value, from, ext: None } }
    fn new_precommit(&self, height: N, round: Round, value: NilOrVal<u64>, from: N) -> Vote { Vote { typ: VoteType::Precommit, height, round, value, from, ext: None } }
}

// What the witnesses say to a driver.
#[allow(dead_code)]
pub mod say {
    use super::*;
    pub const H: N = N(1);
    pub fn val(id: u64) -> Val { Val { id, body: 100 * id } }
    pub fn four() -> Set { Set((1..=4).map(|i| Validator { address: N(i), power: 1 }).collect()) }
    pub fn vote(from: u64, typ: VoteType, r: u32, v: Option<u64>) -> ut::SignedVote<Ctx> {
        ut::SignedMessage::new(Vote { typ, height: H, round: Round::new(r), value: v.map_or(NilOrVal::Nil, NilOrVal::Val), from: N(from), ext: None }, from)
    }
    pub fn proposal(from: u64, r: u32, v: u64, pol: Round) -> ut::SignedProposal<Ctx> {
        ut::SignedMessage::new(Proposal { height: H, round: Round::new(r), value: val(v), pol, from: N(from) }, from)
    }
}
