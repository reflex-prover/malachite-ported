//! How the port's values are read as the specification's.
use vstd::prelude::*;
use super::types::*;
use crate::protocol::Tendermint::types as t;

verus! {

/// The specification's types, read off the application's.
pub struct Sh<Ctx: Context> { c: core::marker::PhantomData<Ctx> }

impl<Ctx: Context> t::Dom for Sh<Ctx> {
    type Addr = Ctx::Address;
    type Height = Ctx::Height;
    type Value = Ctx::Value;
    type Id = ValueId<Ctx>;
    open spec fn id(v: Ctx::Value) -> ValueId<Ctx> { v.spec_id() }
}

pub open spec fn kindv(k: VoteType) -> t::Kind {
    match k { VoteType::Prevote => t::Kind::Prevote, VoteType::Precommit => t::Kind::Precommit }
}

pub open spec fn idv<Id>(v: NilOrVal<Id>) -> Option<Id> {
    match v { NilOrVal::Nil => None, NilOrVal::Val(x) => Some(x) }
}

pub open spec fn vote_v<Ctx: Context>(v: Vote<Ctx>) -> t::Vote<Sh<Ctx>> {
    t::Vote { kind: kindv(v.typ), height: v.height, round: rv(v.round), id: idv(v.value), from: v.validator_address }
}

pub open spec fn prop_v<Ctx: Context>(p: Proposal<Ctx>) -> t::Prop<Sh<Ctx>> {
    t::Prop { height: p.height, round: rv(p.round), value: p.value, pol: rv(p.pol_round), from: p.validator_address }
}

/// Rounds are read one to one.
pub proof fn lemma_rv(a: Round, b: Round)
    ensures rv(a) == rv(b) ==> a == b,
{
}

} // verus!
