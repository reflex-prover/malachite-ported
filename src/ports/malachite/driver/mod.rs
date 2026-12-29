//! core-driver: feeds the state machine with what the votes and proposals received amount to.
pub mod input;
pub mod output;
pub mod error;
pub mod prompt;
pub mod proposal_keeper;
pub mod model;
pub mod coupling;
pub mod settled;
pub mod arrivals;
pub mod claims;
pub mod mux;
pub mod feed;
pub mod glue;
pub mod takes;
pub mod driver;
