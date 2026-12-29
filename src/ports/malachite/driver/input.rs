//! Events that can be received by the driver.
use vstd::prelude::*;
use super::super::types::*;

verus! {

/// Events that can be received by the [`Driver`](super::driver::Driver).
pub enum Input<Ctx: Context> {
    /// Start a new round with the given proposer
    NewRound(Ctx::Height, Round, Ctx::Address),

    /// Propose a value for the given round
    ProposeValue(Round, Ctx::Value),

    /// Receive a proposal, of the given validity
    Proposal(SignedProposal<Ctx>, Validity),

    /// Receive a vote
    Vote(SignedVote<Ctx>),

    /// Receive an extended commit certificate.
    CommitCertificate(ExtendedCommitCertificate<Ctx>),

    /// Received a polka certificate
    PolkaCertificate(PolkaCertificate<Ctx>),

    /// Receive a timeout
    TimeoutElapsed(Timeout),

    /// Decide on a value from sync.
    /// The commit certificate must already be stored in the driver.
    /// Takes an unsigned proposal and goes through the state machine.
    SyncDecision(Proposal<Ctx>),
}

} // verus!
