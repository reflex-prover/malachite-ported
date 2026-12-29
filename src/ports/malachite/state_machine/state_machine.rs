//! The consensus state machine.
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::input::Input;
use super::output::Output;
use super::state::*;
use super::transition::Transition;
use crate::protocol::Tendermint::types::Clock;

verus! {

/// Immutable information about the input and our node:
/// - Address of our node
/// - Proposer for the round we are at
/// - Round for which the input is for, can be different than the round we are at
pub struct Info<'a, Ctx: Context> {
    /// The round for which the input is for, can be different than the round we are at
    pub input_round: Round,
    /// Address of our node
    pub address: &'a Ctx::Address,
    /// Proposer for the round we are at
    pub proposer: &'a Ctx::Address,
}

impl<'a, Ctx: Context> Info<'a, Ctx> {
    /// Create a new `Info` instance.
    pub fn new(input_round: Round, address: &'a Ctx::Address, proposer: &'a Ctx::Address) -> (r: Self)
        ensures r.input_round == input_round, r.address == address, r.proposer == proposer,
    { Self { input_round, address, proposer } }

    /// Create a new `Info` instance where we are the proposer.
    pub fn new_proposer(input_round: Round, address: &'a Ctx::Address) -> (r: Self)
        ensures r.input_round == input_round, r.address == address, r.proposer == address,
    { Self { input_round, address, proposer: address } }

    /// Check if we are the proposer for the round we are at.
    // [port, T1]
    pub fn is_proposer(&self) -> (b: bool)
        ensures b == (*self.address == *self.proposer),
    { self.address.eq(self.proposer) }
}

// ---------------------------------------------------------------
// What `apply` does, for every state and every input
// ---------------------------------------------------------------

/// The result: the state but for its timers, the timers, the output, and whether the input did something.
pub struct Next<Ctx: Context> {
    pub s: State<Ctx>,
    pub timers: ISet<Clock>,
    pub out: Option<Output<Ctx>>,
    pub valid: bool,
}

pub open spec fn vote_out<Ctx: Context>(s: State<Ctx>, me: Ctx::Address, typ: VoteType, value: NilOrVal<ValueId<Ctx>>) -> Option<Output<Ctx>> {
    Some(Output::Vote(Vote { typ, height: s.height, round: s.round, value, validator_address: me, extension: None }))
}

pub open spec fn prop_out<Ctx: Context>(s: State<Ctx>, me: Ctx::Address, value: Ctx::Value, pol_round: Round) -> Option<Output<Ctx>> {
    Some(Output::Proposal(Proposal { height: s.height, round: s.round, value, pol_round, validator_address: me }))
}

/// L22's prevote of a valid proposal.
pub open spec fn fresh<Ctx: Context>(s: State<Ctx>, p: Proposal<Ctx>) -> NilOrVal<ValueId<Ctx>> {
    match s.locked {
        Some(l) => if l.value.spec_id() == p.value.spec_id() { NilOrVal::Val(p.value.spec_id()) } else { NilOrVal::Nil },
        None => NilOrVal::Val(p.value.spec_id()),
    }
}

/// L28's prevote of a valid proposal.
pub open spec fn again<Ctx: Context>(s: State<Ctx>, p: Proposal<Ctx>) -> NilOrVal<ValueId<Ctx>> {
    match s.locked {
        Some(l) => if rv(l.round) <= rv(p.pol_round) || l.value.spec_id() == p.value.spec_id() { NilOrVal::Val(p.value.spec_id()) } else { NilOrVal::Nil },
        None => NilOrVal::Val(p.value.spec_id()),
    }
}

/// The proposal names an earlier round's polka.
pub open spec fn pol_ok<Ctx: Context>(s: State<Ctx>, p: Proposal<Ctx>) -> bool {
    rv(p.pol_round) >= 0 && rv(p.pol_round) < rv(s.round)
}

pub open spec fn next_of<Ctx: Context>(s: State<Ctx>, me: Ctx::Address, proposer: Ctx::Address, input_round: Round, input: Input<Ctx>) -> Next<Ctx> {
    let tm = timers_v(s.scheduled_timeouts);
    let ignored = Next::<Ctx> { s, timers: tm, out: None, valid: false };
    let here = s.round == input_round;
    let val = |p: Proposal<Ctx>| Some(RoundValue { value: p.value, round: s.round });
    let step = |x: Step, o: Option<Output<Ctx>>| Next::<Ctx> { s: State { step: x, ..s }, timers: tm, out: o, valid: true };
    let skip = |r: Round| Next::<Ctx> { s: State { step: Step::Unstarted, round: r, ..s }, timers: ISet::empty(), out: Some(Output::NewRound(r)), valid: true };
    if s.step == Step::Commit { ignored } else {
        match input {
            Input::NewRound(r) => if s.step != Step::Unstarted { ignored } else {
                let s1 = State::<Ctx> { round: r, step: Step::Propose, ..s };
                if me == proposer {
                    match s.valid {
                        Some(v) => Next { s: s1, timers: ISet::empty(), out: prop_out::<Ctx>(s1, me, v.value, v.round), valid: true },
                        None => Next { s: s1, timers: iset![Clock::Propose],
                            out: Some(Output::GetValueAndScheduleTimeout(s.height, r, Timeout { round: r, kind: TimeoutKind::Propose })), valid: true },
                    }
                } else {
                    Next { s: s1, timers: iset![Clock::Propose], out: Some(Output::ScheduleTimeout(Timeout { round: r, kind: TimeoutKind::Propose })), valid: true }
                }
            },
            Input::ProposeValue(v) => if s.step == Step::Propose && here { step(Step::Propose, prop_out::<Ctx>(s, me, v, Round::Nil)) } else { ignored },
            Input::Proposal(p) => if s.step == Step::Propose && here && p.pol_round == Round::Nil {
                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, fresh::<Ctx>(s, p)))
            } else { ignored },
            Input::InvalidProposal => if s.step == Step::Propose && here { step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil)) } else { ignored },
            Input::ProposalAndPolkaPrevious(p) => if s.step == Step::Propose && here && pol_ok::<Ctx>(s, p) {
                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, again::<Ctx>(s, p)))
            } else { ignored },
            Input::InvalidProposalAndPolkaPrevious(p) => if s.step == Step::Propose && here && pol_ok::<Ctx>(s, p) {
                step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil))
            } else { ignored },
            Input::TimeoutPropose => if s.step == Step::Propose && here { step(Step::Prevote, vote_out::<Ctx>(s, me, VoteType::Prevote, NilOrVal::Nil)) } else { ignored },
            Input::PolkaAny => if s.step == Step::Prevote && here {
                Next { s, timers: tm.insert(Clock::Prevote),
                    out: if tm.contains(Clock::Prevote) { None } else { Some(Output::ScheduleTimeout(Timeout { round: s.round, kind: TimeoutKind::Prevote })) }, valid: true }
            } else { ignored },
            Input::PolkaNil => if s.step == Step::Prevote && here { step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil)) } else { ignored },
            Input::TimeoutPrevote => if s.step == Step::Prevote && here { step(Step::Precommit, vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Nil)) } else { ignored },
            Input::ProposalAndPolkaCurrent(p) => if s.step == Step::Prevote && here {
                Next { s: State { step: Step::Precommit, locked: val(p), valid: val(p), ..s }, timers: tm,
                    out: vote_out::<Ctx>(s, me, VoteType::Precommit, NilOrVal::Val(p.value.spec_id())), valid: true }
            } else if s.step == Step::Precommit && here {
                Next { s: State { valid: val(p), ..s }, timers: tm, out: None, valid: true }
            } else { ignored },
            Input::PrecommitAny => if here {
                Next { s, timers: tm.insert(Clock::Precommit),
                    out: if tm.contains(Clock::Precommit) { None } else { Some(Output::ScheduleTimeout(Timeout { round: s.round, kind: TimeoutKind::Precommit })) }, valid: true }
            } else { ignored },
            Input::TimeoutPrecommit => if here { skip(after(s.round)) } else { ignored },
            Input::SkipRound(r) => if rv(s.round) < rv(r) { skip(r) } else { ignored },
            Input::ProposalAndPrecommitValue(p) => match s.decision {
                None => Next { s: State { step: Step::Commit, decision: Some(RoundValue { value: p.value, round: p.round }), ..s }, timers: tm,
                    out: Some(Output::Decision(s.round, p)), valid: true },
                Some(d) => Next { s, timers: tm, out: None, valid: d.value.spec_id() == p.value.spec_id() },
            },
            Input::NoInput => ignored,
        }
    }
}

/// The next round.
pub open spec fn after(r: Round) -> Round {
    match r { Round::Nil => Round::Some(0), Round::Some(x) => Round::Some((x + 1) as u32) }
}

/// When `apply` does not panic: a proposal's polka is of an earlier round than its own, and the round does not overflow.
pub open spec fn applies<Ctx: Context>(s: State<Ctx>, input_round: Round, input: Input<Ctx>) -> bool {
    match input {
        Input::ProposalAndPolkaPrevious(p) => s.step == Step::Propose && s.round == input_round && pol_ok::<Ctx>(s, p) ==> rv(p.pol_round) < rv(p.round),
        Input::TimeoutPrecommit => s.step != Step::Commit && s.round == input_round ==> rv(s.round) < u32::MAX,
        _ => true,
    }
}

/// `t` is what `next_of` says.
pub open spec fn applied<Ctx: Context>(s: State<Ctx>, info: Info<Ctx>, input: Input<Ctx>, t: Transition<Ctx>) -> bool {
    let n = next_of::<Ctx>(s, *info.address, *info.proposer, info.input_round, input);
    &&& t.next_state == (State::<Ctx> { scheduled_timeouts: t.next_state.scheduled_timeouts, ..n.s })
    &&& timers_v(t.next_state.scheduled_timeouts) == n.timers
    &&& t.output == n.out
    &&& t.valid == n.valid
}

/// No input whatever loses a lock, a valid value or a decision.
pub proof fn lemma_kept<Ctx: Context>(s: State<Ctx>, me: Ctx::Address, proposer: Ctx::Address, r: Round, input: Input<Ctx>)
    ensures ({
        let n = next_of::<Ctx>(s, me, proposer, r, input).s;
        &&& s.locked is Some ==> n.locked is Some
        &&& s.valid is Some ==> n.valid is Some
        &&& s.decision is Some ==> n.decision == s.decision
        &&& n.height == s.height
        &&& n.locked != s.locked ==> input is ProposalAndPolkaCurrent
        &&& n.valid != s.valid ==> input is ProposalAndPolkaCurrent
        &&& n.decision != s.decision ==> input is ProposalAndPrecommitValue
    }),
{
}

/// Check that a proposal has a valid Proof-Of-Lock round
// [port, T1]
fn is_valid_pol_round<Ctx: Context>(state: &State<Ctx>, pol_round: Round) -> (b: bool)
    ensures b == (rv(pol_round) >= 0 && rv(pol_round) < rv(state.round)),
{ pol_round.is_defined() && pol_round.lt(&state.round) }

/// Apply an input to the current state at the current round.
///
/// This function takes the current state and round, and an input,
/// and returns the next state and an optional message for the driver to act on.
///
/// Valid transitions result in at least a change to the state and/or an output.
///
/// Commented numbers refer to line numbers in the spec paper.
// [port, T1, T8]
pub fn apply<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, info: &Info<Ctx>, input: Input<Ctx>) -> (t: Transition<Ctx>)
    requires applies::<Ctx>(state, info.input_round, input),
    ensures applied::<Ctx>(state, *info, input, t),
{
    let mut state = state;
    let this_round = state.round == info.input_round;

    match (state.step, input) {
        //
        // From NewRound.
        //

        // L11/L14
        (Step::Unstarted, Input::NewRound(round)) if info.is_proposer() => {
            state.update_round(round);

            // We are the proposer
            propose_valid_or_get_value(ctx, state, info.address)
        }

        // L11/L20
        (Step::Unstarted, Input::NewRound(round)) => {
            state.update_round(round);

            // We are not the proposer
            schedule_timeout_propose(state)
        }

        //
        // From Propose. Input must be for current round.
        //

        // L18
        (Step::Propose, Input::ProposeValue(value)) if this_round => {
            // [port, T7] upstream's `debug_assert!(info.is_proposer())` is not in a release build
            propose(ctx, state, value, info.address)
        }

        // L22 with valid proposal
        (Step::Propose, Input::Proposal(proposal))
            if this_round && proposal.pol_round().is_nil() =>
        {
            prevote(ctx, state, info.address, &proposal)
        }

        // L22 with invalid proposal
        (Step::Propose, Input::InvalidProposal) if this_round => {
            prevote_nil(ctx, state, info.address)
        }

        // L28 with valid proposal
        (Step::Propose, Input::ProposalAndPolkaPrevious(proposal))
            if this_round && is_valid_pol_round(&state, proposal.pol_round()) =>
        {
            prevote_previous(ctx, state, info.address, &proposal)
        }

        // L28 with invalid proposal
        (Step::Propose, Input::InvalidProposalAndPolkaPrevious(proposal))
            if this_round && is_valid_pol_round(&state, proposal.pol_round()) =>
        {
            prevote_nil(ctx, state, info.address)
        }

        // L57
        // We are the proposer.
        (Step::Propose, Input::TimeoutPropose) if this_round && info.is_proposer() => {
            prevote_nil(ctx, state, info.address)
        }

        // L57
        // We are not the proposer.
        (Step::Propose, Input::TimeoutPropose) if this_round => {
            prevote_nil(ctx, state, info.address)
        }

        //
        // From Prevote. Input must be for current round.
        //

        // L34
        (Step::Prevote, Input::PolkaAny) if this_round => {
            schedule_timeout_prevote(state)
        }

        // L45
        (Step::Prevote, Input::PolkaNil) if this_round => {
            precommit_nil(ctx, state, info.address)
        }

        // L36/L37
        // NOTE: Only executed the first time, as the votekeeper will only emit this threshold once.
        (Step::Prevote, Input::ProposalAndPolkaCurrent(proposal)) if this_round => {
            precommit(ctx, state, info.address, proposal)
        }

        // L61
        (Step::Prevote, Input::TimeoutPrevote) if this_round => {
            precommit_nil(ctx, state, info.address)
        }

        //
        // From Precommit
        //

        // L36/L42
        // NOTE: Only executed the first time, as the votekeeper will only emit this threshold once.
        (Step::Precommit, Input::ProposalAndPolkaCurrent(proposal)) if this_round => {
            set_valid_value(state, &proposal)
        }

        //
        // From Commit. No more state transitions.
        //
        (Step::Commit, _) => Transition::invalid(state),

        //
        // From all (except Commit). Various round guards.
        //

        // L47
        (_, Input::PrecommitAny) if this_round => {
            schedule_timeout_precommit(state)
        }

        // L65
        (_, Input::TimeoutPrecommit) if this_round => {
            round_skip(state, info.input_round.increment())
        }

        // L55
        (_, Input::SkipRound(round)) if state.round.lt(&round) => {
            round_skip(state, round)
        }

        // L49
        (_, Input::ProposalAndPrecommitValue(proposal)) => {
            let round = state.round;
            commit(state, round, proposal)
        }

        // Invalid transition.
        _ => Transition::invalid(state),
    }
}

//---------------------------------------------------------------------
// Propose
//---------------------------------------------------------------------

/// `t` is `s1` with these timers, and this output.
pub open spec fn gives<Ctx: Context>(t: Transition<Ctx>, s1: State<Ctx>, timers: ISet<Clock>, out: Option<Output<Ctx>>) -> bool {
    &&& t.next_state == (State::<Ctx> { scheduled_timeouts: t.next_state.scheduled_timeouts, ..s1 })
    &&& timers_v(t.next_state.scheduled_timeouts) == timers
    &&& t.output == out
    &&& t.valid
}

/// No timer is scheduled.
pub open spec fn no_timers(x: ScheduledTimeouts) -> bool { forall|k: TimeoutKind| !#[trigger] x.has(k) }

/// We are the proposer. Propose the valid value if present, otherwise schedule timeout propose
/// and ask for a value.
///
/// Ref: L13-L16, L19
///
/// Transitions from `Step::Unstarted` to `Step::Propose`, therefore called just once per round.
// [port, T1, T8]
pub fn propose_valid_or_get_value<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, address: &Ctx::Address) -> (t: Transition<Ctx>)
    requires no_timers(state.scheduled_timeouts),
    ensures match state.valid {
        Some(v) => gives::<Ctx>(t, State { step: Step::Propose, ..state }, ISet::empty(), prop_out::<Ctx>(state, *address, v.value, v.round)),
        None => gives::<Ctx>(t, State { step: Step::Propose, ..state }, iset![Clock::Propose],
            Some(Output::GetValueAndScheduleTimeout(state.height, state.round, Timeout { round: state.round, kind: TimeoutKind::Propose }))),
    },
{
    let mut state = state;
    let ghost s0 = state;
    match &state.valid {
        Some(round_value) => {
            // L16
            let pol_round = round_value.round;
            let proposal = Output::proposal(ctx, state.height.clone(), state.round, round_value.value.clone(), pol_round, address.clone());

            assert(timers_v(state.scheduled_timeouts) =~= ISet::empty());
            Transition::to(state.with_step(Step::Propose)).with_output(proposal)
        }
        None => {
            // L18
            let output = Output::get_value_and_schedule_timeout(state.height.clone(), state.round, TimeoutKind::Propose);

            // [port, T7] upstream's `debug_assert!(newly_scheduled)`; it holds
            let newly_scheduled = state.check_timeout(TimeoutKind::Propose);
            assert(newly_scheduled);
            assert(timers_v(state.scheduled_timeouts) =~= iset![Clock::Propose]);
            Transition::to(state.with_step(Step::Propose)).with_output(output)
        }
    }
}

/// We are the proposer; propose the valid value if it exists,
/// otherwise propose the given value.
///
/// Ref: L13, L17-18
// [port, T1, T7, T8]
pub fn propose<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, value: Ctx::Value, address: &Ctx::Address) -> (t: Transition<Ctx>)
    ensures gives::<Ctx>(t, State { step: Step::Propose, ..state }, timers_v(state.scheduled_timeouts), prop_out::<Ctx>(state, *address, value, Round::Nil)),
{
    let proposal = Output::proposal(ctx, state.height.clone(), state.round, value, Round::Nil, address.clone());

    Transition::to(state.with_step(Step::Propose)).with_output(proposal)
}

//---------------------------------------------------------------------
// Prevote
//---------------------------------------------------------------------

/// Received a complete proposal; prevote the value,
/// unless we are locked on something else.
///
/// Ref: L22 with valid proposal
// [port, T1, T7, T8, T11]
pub fn prevote<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, address: &Ctx::Address, proposal: &Proposal<Ctx>) -> (t: Transition<Ctx>)
    requires proposal.pol_round == Round::Nil,
    ensures gives::<Ctx>(t, State { step: Step::Prevote, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Prevote, fresh::<Ctx>(state, *proposal))),
{
    let vr = proposal.pol_round();
    assert(vr == Round::Nil);
    let proposed = proposal.value().id();
    let value = match &state.locked {
        Some(locked) if locked.value.id().eq(&proposed) => {
            // already locked on value
            NilOrVal::Val(proposed)
        }
        Some(_) => {
            // locked on a different value
            NilOrVal::Nil
        }
        None => {
            // not locked, prevote the value
            NilOrVal::Val(proposed)
        }
    };

    let output = Output::prevote(ctx, state.height.clone(), state.round, value, address.clone());
    Transition::to(state.with_step(Step::Prevote)).with_output(output)
}

/// Received a proposal for a previously seen value and a polka from a previous round; prevote the value,
/// unless we are locked on a different value at a higher round.
///
/// Ref: L28
// [port, T1, T2, T7, T8, T11]
pub fn prevote_previous<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, address: &Ctx::Address, proposal: &Proposal<Ctx>) -> (t: Transition<Ctx>)
    requires 0 <= rv(proposal.pol_round) < rv(proposal.round),
    ensures gives::<Ctx>(t, State { step: Step::Prevote, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Prevote, again::<Ctx>(state, *proposal))),
{
    let vr = proposal.pol_round();
    assert(rv(vr) >= rv(Round::Some(0)));
    assert(rv(vr) < rv(proposal.round));

    let proposed = proposal.value().id();
    let value = match &state.locked {
        Some(locked) if locked.round.le(&vr) => {
            // locked on lower or equal round, maybe on different value
            NilOrVal::Val(proposed)
        }
        Some(locked) if locked.value.id().eq(&proposed) => {
            // already locked same value
            NilOrVal::Val(proposed)
        }
        Some(_) => {
            // we're locked on a different value in a higher round, prevote nil
            NilOrVal::Nil
        }
        None => {
            // not locked, prevote the value
            NilOrVal::Val(proposed)
        }
    };

    let output = Output::Vote(new_prevote(ctx, state.height.clone(), state.round, value, address.clone()));
    Transition::to(state.with_step(Step::Prevote)).with_output(output)
}

/// Received a complete proposal for an empty or invalid value, or timed out; prevote nil.
///
/// Ref: L22/L25, L28/L31, L57
// [port, T1, T2]
pub fn prevote_nil<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, address: &Ctx::Address) -> (t: Transition<Ctx>)
    ensures gives::<Ctx>(t, State { step: Step::Prevote, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Prevote, NilOrVal::Nil)),
{
    let output = Output::Vote(new_prevote(ctx, state.height.clone(), state.round, NilOrVal::Nil, address.clone()));

    Transition::to(state.with_step(Step::Prevote)).with_output(output)
}

// ---------------------------------------------------------------------
// Precommit
// ---------------------------------------------------------------------

/// Received a polka for a value; precommit the value.
///
/// Ref: L36
///
/// NOTE: Only one of this and set_valid_value should be called once in a round
///       How do we enforce this?
// [port, T1]
pub fn precommit<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, address: &Ctx::Address, proposal: Proposal<Ctx>) -> (t: Transition<Ctx>)
    ensures
        state.step != Step::Prevote ==> gives::<Ctx>(t, state, timers_v(state.scheduled_timeouts), None),
        state.step == Step::Prevote ==> ({
            let v = Some(RoundValue { value: proposal.value, round: state.round });
            gives::<Ctx>(t, State { step: Step::Precommit, locked: v, valid: v, ..state }, timers_v(state.scheduled_timeouts),
                vote_out::<Ctx>(state, *address, VoteType::Precommit, NilOrVal::Val(proposal.value.spec_id())))
        }),
{
    if state.step != Step::Prevote {
        return Transition::to(state);
    }

    let value = proposal.value();
    let output = Output::precommit(ctx, state.height.clone(), state.round, NilOrVal::Val(value.id()), address.clone());

    let next = state
        .set_locked(value.clone())
        .set_valid(value.clone())
        .with_step(Step::Precommit);

    Transition::to(next).with_output(output)
}

/// Received a polka for nil or timed out of prevote; precommit nil.
///
/// Ref: L44, L61
// [port, T1, T2]
pub fn precommit_nil<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, address: &Ctx::Address) -> (t: Transition<Ctx>)
    ensures gives::<Ctx>(t, State { step: Step::Precommit, ..state }, timers_v(state.scheduled_timeouts), vote_out::<Ctx>(state, *address, VoteType::Precommit, NilOrVal::Nil)),
{
    let output = Output::Vote(new_precommit(ctx, state.height.clone(), state.round, NilOrVal::Nil, address.clone()));

    Transition::to(state.with_step(Step::Precommit)).with_output(output)
}

// ---------------------------------------------------------------------
// Schedule timeouts
// ---------------------------------------------------------------------

/// We're not the proposer; schedule timeout propose.
///
/// Ref: L11, L20
///
/// Transitions from `Step::Unstarted` to `Step::Propose`, therefore called just once per round.
// [port, T8]
pub fn schedule_timeout_propose<Ctx: Context>(state: State<Ctx>) -> (t: Transition<Ctx>)
    requires no_timers(state.scheduled_timeouts),
    ensures gives::<Ctx>(t, State { step: Step::Propose, ..state }, iset![Clock::Propose], Some(Output::ScheduleTimeout(Timeout { round: state.round, kind: TimeoutKind::Propose }))),
{
    let mut state = state;
    // [port, T7] upstream's `debug_assert!(newly_scheduled)`; it holds
    let newly_scheduled = state.check_timeout(TimeoutKind::Propose);
    assert(newly_scheduled);
    assert(timers_v(state.scheduled_timeouts) =~= iset![Clock::Propose]);
    let timeout = Output::schedule_timeout(state.round, TimeoutKind::Propose);
    Transition::to(state.with_step(Step::Propose)).with_output(timeout)
}

/// We received a polka for any; schedule timeout prevote.
///
/// Ref: L34
///
/// This should only be called once in a round, per the spec.
// [port, T8]
pub fn schedule_timeout_prevote<Ctx: Context>(state: State<Ctx>) -> (t: Transition<Ctx>)
    ensures ({
        let tm = timers_v(state.scheduled_timeouts);
        gives::<Ctx>(t, state, tm.insert(Clock::Prevote),
            if tm.contains(Clock::Prevote) { None } else { Some(Output::ScheduleTimeout(Timeout { round: state.round, kind: TimeoutKind::Prevote })) })
    }),
{
    let mut state = state;
    let ghost tm = timers_v(state.scheduled_timeouts);
    if state.check_timeout(TimeoutKind::Prevote) {
        assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Clock::Prevote));
        let output = Output::schedule_timeout(state.round, TimeoutKind::Prevote);
        Transition::to(state).with_output(output)
    } else {
        assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Clock::Prevote));
        Transition::to(state)
    }
}

/// We received +2/3 precommits for any; schedule timeout precommit.
///
/// Ref: L47
///
/// This should only be called once in a round, per the spec.
// [port, T8]
pub fn schedule_timeout_precommit<Ctx: Context>(state: State<Ctx>) -> (t: Transition<Ctx>)
    ensures ({
        let tm = timers_v(state.scheduled_timeouts);
        gives::<Ctx>(t, state, tm.insert(Clock::Precommit),
            if tm.contains(Clock::Precommit) { None } else { Some(Output::ScheduleTimeout(Timeout { round: state.round, kind: TimeoutKind::Precommit })) })
    }),
{
    let mut state = state;
    let ghost tm = timers_v(state.scheduled_timeouts);
    if state.check_timeout(TimeoutKind::Precommit) {
        assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Clock::Precommit));
        let output = Output::schedule_timeout(state.round, TimeoutKind::Precommit);
        Transition::to(state).with_output(output)
    } else {
        assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Clock::Precommit));
        Transition::to(state)
    }
}

//---------------------------------------------------------------------
// Set the valid value.
//---------------------------------------------------------------------

/// We received a polka for a value after we already precommitted.
/// Set the valid value and current round.
///
/// Ref: L36/L42
///
/// NOTE: only one of this and precommit should be called once in a round
pub fn set_valid_value<Ctx: Context>(state: State<Ctx>, proposal: &Proposal<Ctx>) -> (t: Transition<Ctx>)
    ensures gives::<Ctx>(t, State { valid: Some(RoundValue { value: proposal.value, round: state.round }), ..state }, timers_v(state.scheduled_timeouts), None),
{ Transition::to(state.set_valid(proposal.value().clone())) }

//---------------------------------------------------------------------
// New round or height
//---------------------------------------------------------------------

/// We finished a round (timeout precommit) or received +1/3 votes
/// from a higher round. Move to the higher round.
///
/// Ref: L65
pub fn round_skip<Ctx: Context>(state: State<Ctx>, round: Round) -> (t: Transition<Ctx>)
    ensures gives::<Ctx>(t, State { round, step: Step::Unstarted, ..state }, ISet::empty(), Some(Output::NewRound(round))),
{
    let new_state = state.with_round(round).with_step(Step::Unstarted);
    assert(timers_v(new_state.scheduled_timeouts) =~= ISet::empty());
    Transition::to(new_state).with_output(Output::NewRound(round))
}

/// We received +2/3 precommits for a value - commit and decide that value!
///
/// Ref: L49
// [port, T1]
pub fn commit<Ctx: Context>(state: State<Ctx>, round: Round, proposal: Proposal<Ctx>) -> (t: Transition<Ctx>)
    ensures match state.decision {
        Some(d) => t == (Transition::<Ctx> { next_state: state, output: None, valid: d.value.spec_id() == proposal.value.spec_id() }),
        None => gives::<Ctx>(t, State { step: Step::Commit, decision: Some(RoundValue { value: proposal.value, round: proposal.round }), ..state },
            timers_v(state.scheduled_timeouts), Some(Output::Decision(round, proposal))),
    },
{
    match &state.decision {
        // We already decided the same value
        Some(decision) if decision.value.id().eq(&proposal.value().id()) => Transition::to(state),
        // We decided a different value
        Some(_) => Transition::invalid(state),
        // First time we see a decision
        None => {
            let new_state = state
                .set_decision(proposal.round(), proposal.value().clone())
                .with_step(Step::Commit);
            let output = Output::decision(round, proposal.clone());
            Transition::to(new_state).with_output(output)
        }
    }
}

} // verus!
