//! The state maintained by the round state machine
use vstd::prelude::*;
use super::super::types::*;
use super::super::view::*;
use super::input::Input;
use super::state_machine::{Info, applied};
use super::transition::Transition;
use crate::protocol::Tendermint::types::{At, Clock};
use crate::protocol::Tendermint::node as n;

verus! {

/// A value and its associated round
pub struct RoundValue<V> {
    /// The value
    pub value: V,
    /// The round
    pub round: Round,
}

impl<V> RoundValue<V> {
    /// Create a new `RoundValue` instance.
    // [port, T1]
    pub fn new(value: V, round: Round) -> (r: Self)
        ensures r.value == value, r.round == round,
    { Self { value, round } }
}

impl<V: Leaf> Leaf for RoundValue<V> {
    // [port, T9]
    fn clone(&self) -> (r: Self) { RoundValue { value: self.value.clone(), round: self.round } }
    // [port, T9]
    fn eq(&self, other: &Self) -> (b: bool) { self.value.eq(&other.value) && self.round == other.round }
}

/// Tracks which consensus timeouts have already been scheduled in the current round.
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct ScheduledTimeouts {
    pub bits: u8,
}

pub open spec fn bit_of(k: TimeoutKind) -> Option<u8> {
    match k { TimeoutKind::Propose => Some(1u8), TimeoutKind::Prevote => Some(2u8), TimeoutKind::Precommit => Some(4u8), _ => None }
}

impl ScheduledTimeouts {
    const PROPOSE_BIT: u8 = 1;
    const PREVOTE_BIT: u8 = 2;
    const PRECOMMIT_BIT: u8 = 4;

    /// The timer was scheduled in this round.
    pub open spec fn has(&self, k: TimeoutKind) -> bool {
        match bit_of(k) { Some(m) => self.bits & m != 0, None => false }
    }

    // [port, T9]
    pub fn default() -> (r: Self)
        ensures r.bits == 0, forall|k: TimeoutKind| !#[trigger] r.has(k),
    {
        assert(0u8 & 1u8 == 0 && 0u8 & 2u8 == 0 && 0u8 & 4u8 == 0) by (bit_vector);
        ScheduledTimeouts { bits: 0 }
    }

    /// Clears all scheduled timeouts.
    pub fn clear(&mut self)
        ensures self.bits == 0, forall|k: TimeoutKind| !#[trigger] self.has(k),
    {
        assert(0u8 & 1u8 == 0 && 0u8 & 2u8 == 0 && 0u8 & 4u8 == 0) by (bit_vector);
        self.bits = 0;
    }

    /// Checks whether a timeout can be scheduled.
    ///
    /// Returns `true` and records the timeout as scheduled if it wasn't already.
    ///
    /// Untracked timeouts (like Rebroadcast) will always return `false`.
    // [port, T8]
    pub fn check(&mut self, timeout: TimeoutKind) -> (b: bool)
        ensures
            b == (bit_of(timeout) is Some && !old(self).has(timeout)),
            forall|k: TimeoutKind| #[trigger] self.has(k) == (old(self).has(k) || (k == timeout && bit_of(k) is Some)),
    {
        if let Some(mask) = Self::mask(timeout) {
            let was_scheduled = (self.bits & mask) != 0;
            let ghost b0 = self.bits;
            self.bits = self.bits | mask;
            proof {
                assert(mask == 1 || mask == 2 || mask == 4);
                assert(((b0 | mask) & 1u8 != 0) == (b0 & 1u8 != 0 || mask == 1)
                    && ((b0 | mask) & 2u8 != 0) == (b0 & 2u8 != 0 || mask == 2)
                    && ((b0 | mask) & 4u8 != 0) == (b0 & 4u8 != 0 || mask == 4)) by (bit_vector)
                    requires mask == 1 || mask == 2 || mask == 4;
            }
            !was_scheduled
        } else {
            // [port, T7] upstream's `debug_assert!(false, ..)` is not in a release build

            // Untracked timeouts are not scheduled and always return false.
            false
        }
    }

    /// Helper to map a `TimeoutKind` to its specific bitmask.
    /// Returns `None` for timeouts that are not tracked per-round.
    const fn mask(timeout: TimeoutKind) -> (r: Option<u8>)
        ensures r == bit_of(timeout),
    {
        match timeout {
            TimeoutKind::Propose => Some(Self::PROPOSE_BIT),
            TimeoutKind::Prevote => Some(Self::PREVOTE_BIT),
            TimeoutKind::Precommit => Some(Self::PRECOMMIT_BIT),
            _ => None,
        }
    }
}

/// The step of consensus in this round
#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum Step {
    /// The round has not started yet
    Unstarted,

    /// Propose step.
    /// Either we are the proposer or we are waiting for a proposal.
    Propose,

    /// We are at the prevote step.
    Prevote,

    /// We are at the precommit step.
    Precommit,

    /// We have committed and decided on a value
    Commit,
}

/// The state of the consensus state machine
// [port, T7]
pub struct State<Ctx: Context> {
    /// The height of the consensus
    pub height: Ctx::Height,

    /// The round we are at within a height
    pub round: Round,

    /// The step we are at within a round
    pub step: Step,

    /// The value we are locked on, ie. we have received a polka for before we precommitted
    pub locked: Option<RoundValue<Ctx::Value>>,

    /// The value for which we saw a polka
    pub valid: Option<RoundValue<Ctx::Value>>,

    /// The value we have decided on, None if no decision has been made yet.
    /// The decision round is the round of the proposal that we decided on.
    /// It may be different, lower or higher, than the state machine round.
    pub decision: Option<RoundValue<Ctx::Value>>,

    /// Timeouts already scheduled for the current round.
    /// Intended to avoid scheduling the same timeout multiple times.
    pub scheduled_timeouts: ScheduledTimeouts,
}

impl<Ctx: Context> State<Ctx> {
    /// Create a new `State` instance at the given height and round.
    // [port, T7, T9]
    pub fn new(height: Ctx::Height, round: Round) -> (r: Self)
        ensures
            r.height == height, r.round == round, r.step == Step::Unstarted, r.locked is None, r.valid is None, r.decision is None,
            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.has(k),
    {
        Self {
            height,
            round,
            step: Step::Unstarted,
            locked: None,
            valid: None,
            decision: None,
            scheduled_timeouts: ScheduledTimeouts::default(),
        }
    }

    /// Set the round.
    // [port, T8]
    pub fn with_round(self, round: Round) -> (r: Self)
        ensures
            r == (State::<Ctx> { round, scheduled_timeouts: r.scheduled_timeouts, ..self }),
            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.has(k),
    {
        let mut s = self;
        s.update_round(round);
        s
    }

    /// Set the step.
    pub fn with_step(self, step: Step) -> (r: Self)
        ensures r == (State::<Ctx> { step, ..self }),
    { Self { step, ..self } }

    /// Check whether a timeout can be scheduled for the current round.
    ///
    /// Returns `true` and record the timeout as scheduled, if not duplicated.
    /// Otherwise, the timeout was already scheduled and the method returns `false`.
    pub fn check_timeout(&mut self, timeout: TimeoutKind) -> (b: bool)
        ensures
            b == (bit_of(timeout) is Some && !old(self).scheduled_timeouts.has(timeout)),
            *self == (State::<Ctx> { scheduled_timeouts: self.scheduled_timeouts, ..*old(self) }),
            forall|k: TimeoutKind| #[trigger] self.scheduled_timeouts.has(k) == (old(self).scheduled_timeouts.has(k) || (k == timeout && bit_of(k) is Some)),
    { self.scheduled_timeouts.check(timeout) }

    /// Update the state's round.
    pub fn update_round(&mut self, round: Round)
        ensures
            *self == (State::<Ctx> { round, scheduled_timeouts: self.scheduled_timeouts, ..*old(self) }),
            forall|k: TimeoutKind| !#[trigger] self.scheduled_timeouts.has(k),
    {
        self.round = round;
        self.scheduled_timeouts.clear();
    }

    /// Set the locked value.
    pub fn set_locked(self, value: Ctx::Value) -> (r: Self)
        ensures r == (State::<Ctx> { locked: Some(RoundValue { value, round: self.round }), ..self }),
    { Self { locked: Some(RoundValue::new(value, self.round)), ..self } }

    /// Set the valid value.
    pub fn set_valid(self, value: Ctx::Value) -> (r: Self)
        ensures r == (State::<Ctx> { valid: Some(RoundValue { value, round: self.round }), ..self }),
    { Self { valid: Some(RoundValue::new(value, self.round)), ..self } }

    /// Set the value we have decided on.
    pub fn set_decision(self, proposal_round: Round, value: Ctx::Value) -> (r: Self)
        ensures r == (State::<Ctx> { decision: Some(RoundValue { value, round: proposal_round }), ..self }),
    { Self { decision: Some(RoundValue::new(value, proposal_round)), ..self } }

    /// Apply the given input to the current state, triggering a transition.
    pub fn apply(self, ctx: &Ctx, data: &Info<Ctx>, input: Input<Ctx>) -> (t: Transition<Ctx>)
        requires super::state_machine::applies::<Ctx>(self, data.input_round, input),
        ensures applied::<Ctx>(self, *data, input, t),
    { super::state_machine::apply(ctx, self, data, input) }

    /// [port, T9] upstream's derived `Clone`
    pub fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        State { height: self.height.clone(), round: self.round, step: self.step, locked: self.locked.clone(), valid: self.valid.clone(),
            decision: self.decision.clone(), scheduled_timeouts: self.scheduled_timeouts }
    }

    /// [port, T4] upstream's `Default`, which `mem::take` leaves behind
    // [port, T1]
    pub fn default() -> (r: Self)
        ensures r.round == Round::Nil, r.step == Step::Unstarted, r.locked is None, r.valid is None, r.decision is None,
            forall|k: TimeoutKind| !#[trigger] r.scheduled_timeouts.has(k),
    { Self::new(<Ctx::Height as Height>::zero(), Round::Nil) }
}

// ---------------------------------------------------------------
// The state as the specification's
// ---------------------------------------------------------------

pub open spec fn stepv(s: Step) -> n::Step {
    match s { Step::Unstarted => n::Step::Unstarted, Step::Propose => n::Step::Propose, Step::Prevote => n::Step::Prevote,
        Step::Precommit => n::Step::Precommit, Step::Commit => n::Step::Commit }
}

pub open spec fn at_v<Ctx: Context>(x: Option<RoundValue<Ctx::Value>>) -> Option<At<Sh<Ctx>>> {
    match x { Some(v) => Some(At { value: v.value, round: rv(v.round) }), None => None }
}

/// The timers scheduled in the round.
pub open spec fn timers_v(t: ScheduledTimeouts) -> ISet<Clock> {
    ISet::new(|c: Clock| match c { Clock::Propose => t.has(TimeoutKind::Propose), Clock::Prevote => t.has(TimeoutKind::Prevote), Clock::Precommit => t.has(TimeoutKind::Precommit) })
}

/// The round, with the driver's "no round yet" read as round 0 not started.
pub open spec fn round_v(r: Round) -> int { if r == Round::Nil { 0 } else { rv(r) } }

} // verus!
