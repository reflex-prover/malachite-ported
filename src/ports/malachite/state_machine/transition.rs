//! A transition taken by the state machine after processing an input.
use vstd::prelude::*;
use super::super::types::*;
use super::output::Output;
use super::state::State;

verus! {

/// A transition taken by the state machine after processing an input.
pub struct Transition<Ctx: Context> {
    /// The next state to transition to.
    pub next_state: State<Ctx>,
    /// The output to emit.
    pub output: Option<Output<Ctx>>,
    /// Whether the transition is valid or not.
    pub valid: bool,
}

impl<Ctx: Context> Transition<Ctx> {
    /// Build a new valid transition to the given next state.
    pub fn to(next_state: State<Ctx>) -> (r: Self)
        ensures r == (Transition::<Ctx> { next_state, output: None, valid: true }),
    { Self { next_state, output: None, valid: true } }

    /// Build a new invalid transition to the given next state.
    pub fn invalid(next_state: State<Ctx>) -> (r: Self)
        ensures r == (Transition::<Ctx> { next_state, output: None, valid: false }),
    { Self { next_state, output: None, valid: false } }

    /// Set the output of the transition.
    // [port, T8]
    pub fn with_output(self, output: Output<Ctx>) -> (r: Self)
        ensures r == (Transition::<Ctx> { output: Some(output), ..self }),
    { Self { output: Some(output), ..self } }
}

} // verus!
