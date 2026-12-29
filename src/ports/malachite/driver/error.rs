//! The type of errors that can be yielded by the driver.
use vstd::prelude::*;
use super::super::types::*;

verus! {

/// The type of errors that can be yielded by the `Driver`.
pub enum Error<Ctx: Context> {
    /// No proposer was set for this round
    NoProposer(Ctx::Height, Round),

    /// Proposer not found
    ProposerNotFound(Ctx::Address),

    /// Validator not found in validator set
    ValidatorNotFound(Ctx::Address),

    /// Received a proposal for another height
    InvalidProposalHeight {
        /// Proposal height
        proposal_height: Ctx::Height,
        /// Consensus height
        consensus_height: Ctx::Height,
    },

    /// Received a vote for another height
    InvalidVoteHeight {
        /// Vote height
        vote_height: Ctx::Height,
        /// Consensus height
        consensus_height: Ctx::Height,
    },

    /// Received a certificate for another height
    InvalidCertificateHeight {
        /// Certificate height
        certificate_height: Ctx::Height,
        /// Consensus height
        consensus_height: Ctx::Height,
    },

    /// Commit certificate not found for the given round and value
    CertificateNotFound {
        /// The round
        round: Round,
        /// The value ID
        value_id: ValueId<Ctx>,
    },
}

} // verus!
