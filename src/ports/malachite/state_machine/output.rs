//! Outputs of the round state machine.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use crate::protocol::Tendermint::types as t;

verus! {

/// Output of the round state machine.
pub enum Output<Ctx: Context> {
    /// Move to the new round.
    NewRound(Round),

    /// Broadcast the proposal.
    Proposal(Proposal<Ctx>),

    /// Broadcast the vote.
    Vote(Vote<Ctx>),

    /// Schedule the timeout.
    ScheduleTimeout(Timeout),

    /// Ask for a value at the given height, round and to schedule a timeout.
    /// The timeout tells the proposal builder how long it has to build a value.
    GetValueAndScheduleTimeout(Ctx::Height, Round, Timeout),

    /// Decide the value.
    Decision(Round, Proposal<Ctx>),
}

/// The timer of a timeout.
pub open spec fn clock_of(k: TimeoutKind) -> Option<t::Clock> {
    match k { TimeoutKind::Propose => Some(t::Clock::Propose), TimeoutKind::Prevote => Some(t::Clock::Prevote), TimeoutKind::Precommit => Some(t::Clock::Precommit), _ => None }
}

pub open spec fn schedule_v<Ctx: Context>(x: Timeout) -> Seq<t::Out<Sh<Ctx>>> {
    match clock_of(x.kind) { Some(c) => seq![t::Out::Schedule(c, rv(x.round))], None => Seq::empty() }
}

/// What an output hands out, in the specification's words.
pub open spec fn out_v<Ctx: Context>(o: Output<Ctx>) -> Seq<t::Out<Sh<Ctx>>> {
    match o {
        Output::NewRound(r) => seq![t::Out::NewRound(rv(r))],
        Output::Proposal(p) => seq![t::Out::Net(t::Msg::Prop(prop_v::<Ctx>(p)))],
        Output::Vote(v) => seq![t::Out::Net(t::Msg::Vote(vote_v::<Ctx>(v)))],
        Output::ScheduleTimeout(x) => schedule_v::<Ctx>(x),
        Output::GetValueAndScheduleTimeout(h, r, x) => schedule_v::<Ctx>(x).push(t::Out::GetValue(rv(r))),
        Output::Decision(r, p) => seq![t::Out::Decide(rv(r), prop_v::<Ctx>(p))],
    }
}

impl<Ctx: Context> Output<Ctx> {
    /// Build a `Proposal` output.
    // [port, T2]
    pub fn proposal(ctx: &Ctx, height: Ctx::Height, round: Round, value: Ctx::Value, pol_round: Round, address: Ctx::Address) -> (r: Self)
        ensures r == Output::<Ctx>::Proposal(Proposal { height, round, value, pol_round, validator_address: address }),
    { Output::Proposal(new_proposal(ctx, height, round, value, pol_round, address)) }

    /// Build a `Vote` output for a prevote.
    // [port, T2]
    pub fn prevote(ctx: &Ctx, height: Ctx::Height, round: Round, value_id: NilOrVal<ValueId<Ctx>>, address: Ctx::Address) -> (r: Self)
        ensures r == Output::<Ctx>::Vote(Vote { typ: VoteType::Prevote, height, round, value: value_id, validator_address: address, extension: None }),
    { Output::Vote(new_prevote(ctx, height, round, value_id, address)) }

    /// Build a `Vote` output for a precommit.
    // [port, T2]
    pub fn precommit(ctx: &Ctx, height: Ctx::Height, round: Round, value_id: NilOrVal<ValueId<Ctx>>, address: Ctx::Address) -> (r: Self)
        ensures r == Output::<Ctx>::Vote(Vote { typ: VoteType::Precommit, height, round, value: value_id, validator_address: address, extension: None }),
    { Output::Vote(new_precommit(ctx, height, round, value_id, address)) }

    /// Build a `ScheduleTimeout` output.
    pub fn schedule_timeout(round: Round, step: TimeoutKind) -> (r: Self)
        ensures r == Output::<Ctx>::ScheduleTimeout(Timeout { round, kind: step }),
    { Output::ScheduleTimeout(Timeout { round, kind: step }) }

    /// Build a `GetValue` output.
    pub fn get_value_and_schedule_timeout(height: Ctx::Height, round: Round, step: TimeoutKind) -> (r: Self)
        ensures r == Output::<Ctx>::GetValueAndScheduleTimeout(height, round, Timeout { round, kind: step }),
    { Output::GetValueAndScheduleTimeout(height, round, Timeout { round, kind: step }) }

    /// Build a `Decision` output.
    pub fn decision(round: Round, proposal: Proposal<Ctx>) -> (r: Self)
        ensures r == Output::<Ctx>::Decision(round, proposal),
    { Output::Decision(round, proposal) }
}

} // verus!
