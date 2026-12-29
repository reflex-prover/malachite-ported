//! Malachite's consensus core, ported (circlefin/malachite at the commit in third_party/malachite.lock):
//! `types` (core-types), `votekeeper` (core-votekeeper), `state_machine` (core-state-machine), `driver` (core-driver).
//! What changed from upstream is tagged `[port, T<n>]` and listed in docs/ghost-log/malachite/port-audit.md.
pub mod types;
pub mod map;
pub mod view;
pub mod votekeeper;
pub mod state_machine;
pub mod driver;
pub mod machine;
pub mod shown;
pub mod reference;
pub mod memory;
pub mod exec_bridge;
pub mod published;
pub mod contracts;
