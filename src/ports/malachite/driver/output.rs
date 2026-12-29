//! Messages emitted by the driver.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use crate::protocol::Tendermint::types as t;

verus! {

/// Messages emitted by the [`Driver`](super::driver::Driver)
pub enum Output<Ctx: Context> {
    /// Start a new round
    NewRound(Ctx::Height, Round),

    /// Broadcast a proposal
    Propose(Proposal<Ctx>),

    /// Broadcast a vote for a value
    Vote(Vote<Ctx>),

    /// Decide on a value
    Decide(Round, Proposal<Ctx>),

    /// Schedule a timeout
    ScheduleTimeout(Timeout),

    /// Ask for a value at the given height, round.
    /// The timeout tells the proposal builder how long it has to build a value.
    GetValue(Ctx::Height, Round, Timeout),
}

// ---------------------------------------------------------------
// What the specification's process hands out, as the driver's output: every field of it
// ---------------------------------------------------------------

pub open spec fn round_of(r: int) -> Round { if r < 0 { Round::Nil } else { Round::Some(r as u32) } }

pub open spec fn kind_of(c: t::Clock) -> TimeoutKind {
    match c { t::Clock::Propose => TimeoutKind::Propose, t::Clock::Prevote => TimeoutKind::Prevote, t::Clock::Precommit => TimeoutKind::Precommit }
}

pub open spec fn vote_of<Ctx: Context>(v: t::Vote<Sh<Ctx>>) -> Vote<Ctx> {
    Vote {
        typ: match v.kind { t::Kind::Prevote => VoteType::Prevote, t::Kind::Precommit => VoteType::Precommit },
        height: v.height, round: round_of(v.round), value: match v.id { Some(x) => NilOrVal::Val(x), None => NilOrVal::Nil },
        validator_address: v.from, extension: None,
    }
}

pub open spec fn prop_of<Ctx: Context>(p: t::Prop<Sh<Ctx>>) -> Proposal<Ctx> {
    Proposal { height: p.height, round: round_of(p.round), value: p.value, pol_round: round_of(p.pol), validator_address: p.from }
}

/// The driver's output that says `x`, at height `h`.
pub open spec fn raise<Ctx: Context>(h: Ctx::Height, x: t::Out<Sh<Ctx>>) -> Output<Ctx> {
    match x {
        t::Out::NewRound(r) => Output::NewRound(h, round_of(r)),
        t::Out::Net(t::Msg::Prop(p)) => Output::Propose(prop_of::<Ctx>(p)),
        t::Out::Net(t::Msg::Vote(v)) => Output::Vote(vote_of::<Ctx>(v)),
        t::Out::Decide(r, p) => Output::Decide(round_of(r), prop_of::<Ctx>(p)),
        t::Out::Schedule(c, r) => Output::ScheduleTimeout(Timeout { kind: kind_of(c), round: round_of(r) }),
        t::Out::GetValue(r) => Output::GetValue(h, round_of(r), Timeout { kind: TimeoutKind::Propose, round: round_of(r) }),
    }
}

pub open spec fn raise_all<Ctx: Context>(h: Ctx::Height, xs: Seq<t::Out<Sh<Ctx>>>) -> Seq<Output<Ctx>> {
    xs.map_values(|x: t::Out<Sh<Ctx>>| raise::<Ctx>(h, x))
}

/// The timer a timeout of the state machine's is for.
pub open spec fn clock_v(k: TimeoutKind) -> t::Clock {
    match k { TimeoutKind::Propose => t::Clock::Propose, TimeoutKind::Prevote => t::Clock::Prevote, _ => t::Clock::Precommit }
}

/// The driver's output, in the specification's words.
pub open spec fn lower<Ctx: Context>(o: Output<Ctx>) -> t::Out<Sh<Ctx>> {
    match o {
        Output::NewRound(h, r) => t::Out::NewRound(rv(r)),
        Output::Propose(p) => t::Out::Net(t::Msg::Prop(prop_v::<Ctx>(p))),
        Output::Vote(v) => t::Out::Net(t::Msg::Vote(vote_v::<Ctx>(v))),
        Output::Decide(r, p) => t::Out::Decide(rv(r), prop_v::<Ctx>(p)),
        Output::ScheduleTimeout(x) => t::Out::Schedule(clock_v(x.kind), rv(x.round)),
        Output::GetValue(h, r, x) => t::Out::GetValue(rv(r)),
    }
}

pub open spec fn lower_all<Ctx: Context>(os: Seq<Output<Ctx>>) -> Seq<t::Out<Sh<Ctx>>> {
    os.map_values(|o: Output<Ctx>| lower::<Ctx>(o))
}

/// The outputs are exactly these, one by one: read as the specification's they are `xs`, and each has every field that `xs`
/// gives it.
pub open spec fn exactly<Ctx: Context>(h: Ctx::Height, os: Seq<Output<Ctx>>, xs: Seq<t::Out<Sh<Ctx>>>) -> bool {
    os == raise_all::<Ctx>(h, xs) && lower_all::<Ctx>(os) == xs
}

pub proof fn lemma_exactly_add<Ctx: Context>(h: Ctx::Height, os: Seq<Output<Ctx>>, xs: Seq<t::Out<Sh<Ctx>>>, ps: Seq<Output<Ctx>>, ys: Seq<t::Out<Sh<Ctx>>>)
    requires exactly::<Ctx>(h, os, xs), exactly::<Ctx>(h, ps, ys),
    ensures exactly::<Ctx>(h, os + ps, xs + ys),
{
    assert(raise_all::<Ctx>(h, xs + ys) =~= raise_all::<Ctx>(h, xs) + raise_all::<Ctx>(h, ys));
    assert(lower_all::<Ctx>(os + ps) =~= lower_all::<Ctx>(os) + lower_all::<Ctx>(ps));
}

pub proof fn lemma_exactly_none<Ctx: Context>(h: Ctx::Height)
    ensures exactly::<Ctx>(h, Seq::empty(), Seq::empty()),
{
    assert(raise_all::<Ctx>(h, Seq::empty()) =~= Seq::empty());
    assert(lower_all::<Ctx>(Seq::empty()) =~= Seq::empty());
}

pub proof fn lemma_round_of(r: Round)
    ensures round_of(rv(r)) == r,
{
}

} // verus!
