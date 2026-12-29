# malachite: port ledger

Source: [malachite](https://github.com/circlefin/malachite/tree/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates) at 0a7347f3, under Apache-2.0
(the license is copied into the port): the crates `core-driver`, `core-votekeeper` and `core-state-machine`, and of `core-types` the files
`certificate`, `context`, `proposal`, `round`, `signed_message`, `threshold`, `timeout`, `validator_set`, `value` and `vote`, and the aliases in `lib`. The port combines the selected `core-types` files in `types.rs`. The inventory covers Rust under the four `src` trees. It excludes the Cargo manifests and six external integration test files. Exclusions within `src` are [below](#files-that-are-not-ported).

`scripts/malachite/port_diff.sh` reads both sides as tokens, removes from the port what Verus erases, and compares them function by function, and the structs, enums, constants and type aliases field by field. It fails on a
difference that has no tag in the code or no row here, and on a row for no difference. `scripts/malachite/diff.sh` runs both sides on the same random
inputs and compares results and public state after completed calls. It uses separate predictions for proposal evidence.
The [hunk ledger](#hunk-ledger) checks precise source ranges and normalized edits. These are structural checks on this pin. They do not prove semantic equivalence or determine whether a manual exclusion is justified.

The port changes one behavior to fix [F2](findings.md), in the evidence that the driver makes by itself.

## Read as the same

Before it compares, `port_diff.py` rewrites both sides by the rules in its table `READINGS`: log lines removed; `Ctx::Proposal`, `Ctx::Vote` and `Ctx::Validator`
as the port's structs; a signed message's `Deref`; `Weight`, an alias of `VotingPower`; two import paths; lifetimes, and the one bound `Ctx: Context`. In types and constants also (`TYPE_READINGS`): `BTreeMap` and `BTreeSet` as the
port's maps (T5), `Duration` as `u128` (T3), the aliases `ValueId<Ctx>` and `Signature<Ctx>` as what they stand for, `1 << n` as its value, a type parameter by its place, and who may see a field. A result that the port names
so that a proof can stand before its use (`NAMED`) is read as the result itself, and a match arm with braces as one without.

## Kinds of change

| Tag | Change | Reason and scope |
|---|---|---|
| T1 | The bounds `Clone + Eq + Ord` of the application's types as the trait `Leaf`; `==`, `<` and a copy as `eq`, `lt` and `clone` | Structural equality for retained payloads. The evidence searches use `matches_vote` for the separate [signed vote law](host-contract.md) |
| T2 | The traits `Vote`, `Proposal` and `Validator` as the structs whose fields their accessors return, and the constructors in `Context` as functions | An implementation that is no plain record is outside the claim. Nor is one covered whose vote constructors give an extension, whose proposals are equal by anything but height, round, value, POL round and proposer, or whose `extend` changes more than the extension. Upstream's traits allow the first two, and there upstream and the port differ: see the [host contract](host-contract.md#what-the-applications-types-must-do-typesrs) |
| T3 | A duration as its nanoseconds | The core only hands it on |
| T4 | `mem::take` and `mem::replace` as `replace`, over `vstd`'s `swap` | The same value stays behind |
| T5 | `BTreeMap` and `BTreeSet` as vectors of entries with distinct keys | Upstream's maps find a key by `cmp`, the port's by `eq`. The [host contract](host-contract.md) asks that the two agree. Decisions and compared bindings do not depend on map order. Public vectors reveal physical order, which insertion and swap removal can change. The API differs |
| T6 | An entry changed in place (`entry`, `get_mut`, `iter_mut`) as taken out and put back, or changed by its index | No path leaves between the two |
| T7 | Drop debug assertions, trace calls and trace storage | Compare with debug assertions disabled and the independent Cargo feature `debug` off. Retain effectful calls such as updating a timer before the assertion. The trace feature can be enabled even in release |
| T8 | Expand fallible calls, guards, iterator methods and loops, spell out types and use local mutable copies | Preserve branch conditions, results and required effects. Both evidence searches stop at the first duplicate as in `.any()`. A removed entry is restored before leaving a branch (T6). Control flow need not be syntactically identical |
| T9 | Derived and default implementations written out; `vec![]` as `Vec::new()`; a vector where upstream lends a slice or gives an iterator | A copy of the same elements in the same order, a vote's extension included. Structural vote equality includes the extension and is separate from the Vote API comparison. Structural proposal equality compares height, round, value, POL round and proposer. The application's `clone` and proposal `==` must do the same ([host contract](host-contract.md#what-the-applications-types-must-do-typesrs)) |
| T10 | Replace `votes_mut()` with `detect_vote_equivocation` | Performs the evidence check on the same borrowed keeper. Arbitrary mutation by a caller is outside the interface |
| T11 | Remove or discharge panic paths using preconditions and invariants | In-contract calls avoid these panics. Outside the contract either side may panic. In particular `ValuesWeights::add` and `sub` still unwrap checked arithmetic |
| T12 | Remove temporary variables used only for logging | They carry no state across the call and supply no protocol result |
| T13 | Verus scaffolding, declarations and contracts, proofs, views and harness | No additional upstream transition. Includes the verified host call boundary and independent callers |
| T14 | Omission | See the specific exclusion or host obligation in the tables below |
| T15 | Source layout and notation | Comments, import paths, attributes, module organization and the readings listed above |
| F2 | The driver does not by itself make evidence of one proposal twice ([findings](findings.md)). Pairs that the host records are kept as at the pin | The only exception to matching the compared results and bindings in `diff.rs` |

## Changed functions

| Function | Tags | Note |
|---|---|---|
| `driver.rs: Driver::apply_commit_certificate` | T1 |  |
| `driver.rs: Driver::apply_decide_on_sync` | T1, T7, T8 |  |
| `driver.rs: Driver::apply_input` | T8 | The proposer is looked up before the state is taken, as in upstream since the fix of [F1](findings.md). |
| `driver.rs: Driver::apply_new_round` | T1 |  |
| `driver.rs: Driver::apply_polka_certificate` | T1 |  |
| `driver.rs: Driver::apply_proposal` | T1 |  |
| `driver.rs: Driver::apply_timeout` | T8 |  |
| `driver.rs: Driver::apply_vote` | T1, T8 |  |
| `driver.rs: Driver::decided_value` | T8 |  |
| `driver.rs: Driver::ensure_precommit_round_certificate` | T8 |  |
| `driver.rs: Driver::get_proposer` | T8 |  |
| `driver.rs: Driver::height` | T1 |  |
| `driver.rs: Driver::lift_vote_output` | T1, T8 |  |
| `driver.rs: Driver::move_to_height` | T9 |  |
| `driver.rs: Driver::new` | T9 |  |
| `driver.rs: Driver::pending_inputs` | T9 | A test helper in upstream; always empty between calls. |
| `driver.rs: Driver::process` | T4, T8, T9 | The loop over the pending inputs is upstream's, with the vector taken out in the same way. |
| `driver.rs: Driver::proposals_and_validities_for_round` | T9 |  |
| `driver.rs: Driver::restore_precommits` | T6, T8, T9 |  |
| `driver.rs: Driver::set_last_vote_cast` | T11 |  |
| `driver.rs: Driver::store_precommit_any_round_certificate` | T1, T8, T9, T11 |  |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate` | T1, T8, T9 |  |
| `driver.rs: Driver::store_skip_round_certificate` | T1, T5, T8, T9, T11 |  |
| `driver.rs: Driver::with_round_state` | T4, T8, T9 | The same take, call and put back. The closure cannot fail in either. |
| `mux.rs: find_non_value_threshold` | T8, T9 |  |
| `mux.rs: Driver::apply_commit_certificate_votes` | T1, T2, T8 |  |
| `mux.rs: Driver::apply_polka_certificate_votes` | T1, T8 |  |
| `mux.rs: Driver::multiplex_proposal` | T1, T8, T11 |  |
| `mux.rs: Driver::multiplex_step_change` | T1, T8, T9 | Both loops in upstream's order: first the proposals, then the thresholds without a value. |
| `mux.rs: Driver::multiplex_vote_threshold` | T1, T8 |  |
| `mux.rs: Driver::store_and_multiplex_commit_certificate` | T1, T11 |  |
| `mux.rs: Driver::store_and_multiplex_polka_certificate` | T1, T8, T11 |  |
| `mux.rs: Driver::store_and_multiplex_proposal` | T11 |  |
| `proposal_keeper.rs: EvidenceMap::add` | T1, T6, T7, T8, T9 |  |
| `proposal_keeper.rs: EvidenceMap::is_empty` | T5, T9 |  |
| `proposal_keeper.rs: EvidenceMap::len` | T5 |  |
| `proposal_keeper.rs: EvidenceMap::new` | T5, T9 |  |
| `proposal_keeper.rs: PerRound::add` | T6 |  |
| `proposal_keeper.rs: PerRound::check_equivocation` | T11, F2 |  |
| `proposal_keeper.rs: PerRound::contains_message_with_validity` | T8, T9 |  |
| `proposal_keeper.rs: PerRound::get_first_proposal` | T8 |  |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity` | T1, T8, T9 |  |
| `proposal_keeper.rs: PerRound::get_proposals_and_validities` | T9 |  |
| `proposal_keeper.rs: PerRound::update_validity` | T6, T9 |  |
| `proposal_keeper.rs: PerRound::verify_same_validator` | T8, T11 |  |
| `proposal_keeper.rs: ProposalKeeper::get_proposal_and_validity_for_round_and_value` | T8 |  |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round` | T8, T9 |  |
| `proposal_keeper.rs: ProposalKeeper::new` | T5, T9 |  |
| `proposal_keeper.rs: ProposalKeeper::record_evidence` | T12 | Four variables that only a log line reads. |
| `proposal_keeper.rs: ProposalKeeper::store_proposal` | T6, T8, T9 | The round's entry is always put back; nothing in between can leave. |
| `proposal_keeper.rs: ProposalKeeper::take_evidence` | T4 |  |
| `count.rs: VoteCount::new` | T5 |  |
| `evidence.rs: EvidenceMap::add` | T1, T6, T7, T8, T9 | Compare both orders using `matches_vote`. Preserve both complete signed payloads when inserting. |
| `evidence.rs: EvidenceMap::is_empty` | T5, T9 |  |
| `evidence.rs: EvidenceMap::is_full` | T8 |  |
| `evidence.rs: EvidenceMap::len` | T5 |  |
| `evidence.rs: EvidenceMap::new` | T5, T9 |  |
| `keeper.rs: compute_threshold` | T8 | Both guards are the same test; it is made once. |
| `keeper.rs: threshold_to_output` | T1 |  |
| `keeper.rs: PerRound::add` | T1, T6, T9 |  |
| `keeper.rs: PerRound::get_vote` | T6, T8, T9 |  |
| `keeper.rs: PerRound::precommits_for_value` | T6, T8, T9 |  |
| `keeper.rs: PerRound::with_expected_number_of_votes` | T5, T8, T9 | `..Self::default()` written out. The validator set beside the number is ghost code. |
| `keeper.rs: VoteKeeper::apply_vote_inner` | T1, T6, T8, T9 | The count and default round are evaluated even on a hit, preserving the eager argument of `or_insert`. The entry is put back on every path. |
| `keeper.rs: VoteKeeper::commit_certificate` | T1, T8 |  |
| `keeper.rs: VoteKeeper::conflicting_vote` | T1, T8 |  |
| `keeper.rs: VoteKeeper::detect_equivocation` | T8 |  |
| `keeper.rs: VoteKeeper::has_equivocation_evidence` | T1, T8, T9 | Either side can match through `matches_vote`. |
| `keeper.rs: VoteKeeper::has_vote` | T1, T8 |  |
| `keeper.rs: VoteKeeper::is_saturated_conflict` | T1, T8 |  |
| `keeper.rs: VoteKeeper::is_threshold_met` | T8 |  |
| `keeper.rs: VoteKeeper::new` | T5 |  |
| `keeper.rs: VoteKeeper::polka_certificate` | T1, T8 |  |
| `keeper.rs: VoteKeeper::take_evidence` | T4 |  |
| `round_weights.rs: RoundWeights::get` | T1, T8, T9 |  |
| `round_weights.rs: RoundWeights::new` | T5 |  |
| `round_weights.rs: RoundWeights::set_once` | T1, T5, T9 |  |
| `round_weights.rs: RoundWeights::sum` | T5, T8 |  |
| `value_weights.rs: ValuesWeights::add` | T1, T6, T8, T11 |  |
| `value_weights.rs: ValuesWeights::get` | T1, T8 |  |
| `value_weights.rs: ValuesWeights::new` | T5 |  |
| `value_weights.rs: ValuesWeights::sub` | T1, T6, T7, T8, T9, T11 |  |
| `value_weights.rs: ValuesWeights::sum` | T5, T8, T9, T11 |  |
| `state.rs: RoundValue::new` | T1 |  |
| `state.rs: ScheduledTimeouts::check` | T7, T8 |  |
| `state.rs: State::default` | T1, T4 |  |
| `state.rs: State::new` | T7, T9 | Without the `traces` field, which exists under the feature `debug` only. |
| `state.rs: State::with_round` | T8 |  |
| `state_machine.rs: apply` | T1, T7, T8 |  |
| `state_machine.rs: commit` | T1 |  |
| `state_machine.rs: is_valid_pol_round` | T1 |  |
| `state_machine.rs: precommit` | T1 |  |
| `state_machine.rs: precommit_nil` | T1, T2 |  |
| `state_machine.rs: prevote` | T1, T7, T8, T11 |  |
| `state_machine.rs: prevote_nil` | T1, T2 |  |
| `state_machine.rs: prevote_previous` | T1, T2, T7, T8, T11 |  |
| `state_machine.rs: propose` | T1, T7, T8 |  |
| `state_machine.rs: propose_valid_or_get_value` | T1, T7, T8 |  |
| `state_machine.rs: schedule_timeout_precommit` | T8 |  |
| `state_machine.rs: schedule_timeout_prevote` | T8 |  |
| `state_machine.rs: schedule_timeout_propose` | T7, T8 |  |
| `state_machine.rs: Info::is_proposer` | T1 |  |
| `sm/output.rs: Output::precommit` | T2 |  |
| `sm/output.rs: Output::prevote` | T2 |  |
| `sm/output.rs: Output::proposal` | T2 |  |
| `transition.rs: Transition::with_output` | T8 |  |
| `types.rs: EnterRoundCertificate::from_commit_certificate` | T1, T8, T9 |  |
| `types.rs: RoundCertificate::new_from_votes` | T1, T8, T9 | Visit the input vector by index, building one round signature per vote in order. The outer constructor delegates as at the pin. |
| `types.rs: CommitSignature::new`, `types.rs: PolkaSignature::new`, `types.rs: ExtendedCommitSignature::new` | T1 | The associated signature type replaces the alias. Keep the arguments and the extension unchanged. |
| `proposal_keeper.rs: PerRound::proposal_validity_mut` | T6 | Called `proposal_place` in the port. Return the index of the same first match so the caller can update that entry. |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions` | T1, T8, T9 |  |
| `types.rs: PolkaCertificate::new` | T1, T8, T9 |  |
| `types.rs: PolkaCertificate::votes` | T1, T2, T8, T9 |  |
| `types.rs: Proposal::height` | T2 |  |
| `types.rs: Proposal::pol_round` | T2 |  |
| `types.rs: Proposal::round` | T2 |  |
| `types.rs: Proposal::validator_address` | T2 |  |
| `types.rs: Proposal::value` | T2 |  |
| `types.rs: Round::increment` | T9 |  |
| `types.rs: RoundSignature::new` | T2 |  |
| `types.rs: SignedMessage::new` | T2 |  |
| `types.rs: ThresholdParam::is_met` | T8 |  |
| `types.rs: ThresholdParam::min_expected` | T8, T11 | `checked_div(..).expect(..)` as a division, with a denominator that is not 0 as precondition; the driver does not call it. |
| `types.rs: ThresholdParams::default` | T9 |  |
| `types.rs: Validator::address` | T2 |  |
| `types.rs: Validator::voting_power` | T2 |  |
| `types.rs: Vote::extend` | T2 |  |
| `types.rs: Vote::extension` | T2 |  |
| `types.rs: Vote::height` | T2 |  |
| `types.rs: Vote::round` | T2 |  |
| `types.rs: Vote::validator_address` | T2 |  |
| `types.rs: Vote::value` | T2 |  |
| `types.rs: Vote::vote_type` | T2 |  |

## Functions of the port alone

| Function | Tags | Note |
|---|---|---|
| `driver.rs: Driver::detect_vote_equivocation` | T10 | The host calls `votes_mut()` for this one method only (core-consensus/src/state.rs:259). |
| `evidence.rs: matches_vote` | T1 | Compare deterministic vote fields and the outer signature. The extension and its signature stay in the stored vote. |
| `mux.rs: step_ge` | T9 |  |
| `mux.rs: step_rank` | T9 |  |
| `proposal_keeper.rs: PerRound::default` | T9 |  |
| `keeper.rs: filter_votes` | T6 |  |
| `keeper.rs: Output::clone` | T9 |  |
| `keeper.rs: Output::eq` | T9 |  |
| `keeper.rs: PerRound::find_vote` | T6 |  |
| `state.rs: RoundValue::clone` | T9 |  |
| `state.rs: RoundValue::eq` | T9 |  |
| `state.rs: ScheduledTimeouts::default` | T9 |  |
| `state.rs: State::clone` | T9 |  |
| `types.rs: clone_vec` | T9 |  |
| `types.rs: new_precommit` | T2 |  |
| `types.rs: new_prevote` | T2 |  |
| `types.rs: new_proposal` | T2 |  |
| `types.rs: replace` | T4 | `core::mem::replace`, from `vstd`'s `swap`. |
| `types.rs: NilOrVal::clone` | T9 |  |
| `types.rs: NilOrVal::eq` | T9 |  |
| `types.rs: Option::clone` | T9 |  |
| `types.rs: Option::eq` | T9 |  |
| `types.rs: Proposal::clone` | T9 |  |
| `types.rs: Proposal::eq` | T9 |  |
| `types.rs: Round::clone` | T9 |  |
| `types.rs: Round::eq` | T9 |  |
| `types.rs: Round::le` | T9 |  |
| `types.rs: Round::lt` | T9 |  |
| `types.rs: SignedMessage::clone` | T9 |  |
| `types.rs: SignedMessage::eq` | T9 | Structural equality for the message and signature. |
| `types.rs: Vote::clone` | T9 |  |
| `types.rs: Vote::eq` | T9 | Structural `Leaf` equality includes the extension. Evidence comparisons use `matches_vote`. |
| `map.rs: VecMap::new`, `map.rs: VecSet::new` | T5 | Start with an empty vector. |
| `map.rs: VecMap::position`, `map.rs: VecMap::get`, `map.rs: VecSet::contains` | T5 | Linear search by key equality. |
| `map.rs: VecMap::insert`, `map.rs: VecSet::insert` | T5 | Update a matching key or append a new entry. |
| `map.rs: VecMap::remove` | T5 | Swap removal preserves every other binding. A miss preserves order too. |

## Not ported

| Function | | Why |
|---|---|---|
| `driver.rs: Driver::fmt`, `driver.rs: Driver::get_traces`, `state.rs: State::add_trace`, `state.rs: State::get_traces`, `types.rs: Round::fmt`, `types.rs: Timeout::fmt` | not ported | Printing, traces and formatting. |
| `driver.rs: Driver::votes_mut` | not ported | Replaced by `Driver::detect_vote_equivocation` (T10). |
| `proposal_keeper.rs: EvidenceMap (owned)::into_iter`, `proposal_keeper.rs: EvidenceMap (borrowed)::into_iter`, `proposal_keeper.rs: EvidenceMap::iter`, `proposal_keeper.rs: ProposalKeeper::all_rounds`, `evidence.rs: EvidenceMap (owned)::into_iter`, `evidence.rs: EvidenceMap (borrowed)::into_iter`, `evidence.rs: EvidenceMap::iter`, `keeper.rs: VoteKeeper::all_rounds`, `round_weights.rs: RoundWeights::get_inner`, `types.rs: ValidatorSet::iter` | not ported | External map readers and iterators, including consuming and borrowed iteration. No contracted transition calls them. `EvidenceMap::get` is ported. |
| `keeper.rs: VoteKeeper::rounds`, `keeper.rs: VoteKeeper::max_round` | not ported | Return the number of stored rounds and the greatest stored round (Nil if empty), respectively. No contracted transition uses either query. |
| `types.rs: Timeout::new`, `types.rs: Timeout::propose`, `types.rs: Timeout::prevote`, `types.rs: Timeout::precommit`, `types.rs: Timeout::rebroadcast`, `types.rs: Timeout::finalize_height` | not ported | Convenience constructors outside the core path. The round outputs use struct literals on both sides. |
| `keeper.rs: PerRound::addresses_weights`, `keeper.rs: PerRound::emitted_outputs`, `keeper.rs: PerRound::votes`, `keeper.rs: VoteKeeper::validator_set` | not ported | An accessor for tests, and for the host's log lines; the field is public in the port. |
| `keeper.rs: PerRound::new`, `round_votes.rs: RoundVotes::default`, `round_weights.rs: RoundWeights::default`, `value_weights.rs: ValuesWeights::default` | not ported | Only upstream's own `Default`: the port calls `new`. |
| `types.rs: CommitCertificate::new`, `types.rs: CommitCertificate::votes`, `types.rs: ExtendedCommitCertificate::from_commit_certificate_and_extensions`, `types.rs: ExtendedCommitCertificate::from_votes`, `types.rs: ExtendedCommitCertificate::sort_signatures_by_address`, `types.rs: ExtendedCommitCertificate::vote_extensions`, `types.rs: NilOrVal::as_ref`, `types.rs: NilOrVal::cloned`, `types.rs: NilOrVal::is_nil`, `types.rs: NilOrVal::is_val`, `types.rs: NilOrVal::map`, `types.rs: NilOrVal::value_or_default`, `types.rs: Proposal::take_value`, `types.rs: Round::as_u32`, `types.rs: Round::cmp`, `types.rs: Round From<u32>::from`, `types.rs: Round From<i64>::from`, `types.rs: Round From<Option<u32>>::from`, `types.rs: Round::or`, `types.rs: Round::or_else`, `types.rs: Round::partial_cmp`, `types.rs: RoundCertificate::votes`, `types.rs: SignedMessage::as_ref`, `types.rs: SignedMessage::deref`, `types.rs: SignedMessage::map`, `types.rs: Validator::public_key`, `types.rs: ValidatorSet::get_by_index`, `types.rs: Validity::from_bool`, `types.rs: Validity::is_invalid`, `types.rs: Validity::to_bool`, `types.rs: ValueOrigin::is_consensus`, `types.rs: ValueOrigin::is_sync`, `types.rs: ValuePayload::include_parts`, `types.rs: ValuePayload::proposal_only`, `types.rs: ValueResponse::new`, `types.rs: Vote::take_extension`, `types.rs: Vote::take_value` | not ported | The core never calls it. |
| `types.rs: Context::new_precommit`, `types.rs: Context::new_prevote`, `types.rs: Context::new_proposal`, `types.rs: Context::select_proposer` | not ported | A method of `Context`: `new_proposal`, `new_prevote` and `new_precommit` are functions of the port (T2), and the core never calls `select_proposer`. |
| `types.rs: ValidatorSet::count`, `types.rs: ValidatorSet::get_by_address`, `types.rs: ValidatorSet::total_voting_power`, `types.rs: Value::id` | not ported | A method of a host trait: declared in the port with a contract ([host-contract.md](host-contract.md)). |

## Types and constants

Every struct, enum, constant and type alias of the files above is upstream's, field by field and in upstream's order, but for these. Ghost types, ghost fields and attributes are read over.
The traits that the application implements (`Context`, `Height`, `Value`, `ValidatorSet`) are declared in the port with contracts, and the script does not compare them: see [host-contract.md](host-contract.md).

| Type or constant | Tags | Note |
|---|---|---|
| `map.rs: struct VecMap`, `map.rs: struct VecSet` | T5 | Vectors with unique keys. |
| `state.rs: struct State` | T7 | Without `traces`. |
| `types.rs: struct Proposal`, `types.rs: struct Validator`, `types.rs: struct Vote` | T2 | The fields are what the accessors of upstream's traits return. |
| `types.rs: type Address`, `types.rs: type Extension`, `types.rs: type Id`, `types.rs: type Signature` | T1 | Of `Context` and `Value`. `Signature` is upstream's `SigningScheme::Signature`, named without the scheme. |
| `types.rs: type ValidatorSet` | T2 | A set of the port's `Validator`. |
| `proposal_keeper.rs: type IntoIter (owned)`, `proposal_keeper.rs: type IntoIter (borrowed)`, `proposal_keeper.rs: type Item (owned)`, `proposal_keeper.rs: type Item (borrowed)`, `evidence.rs: type IntoIter (owned)`, `evidence.rs: type IntoIter (borrowed)`, `evidence.rs: type Item (owned)`, `evidence.rs: type Item (borrowed)` | not ported | Of the iterators over evidence, which are not ported. |
| `types.rs: const F_PLUS_ONE`, `types.rs: const TWO_F_PLUS_ONE` | not ported | Used in `ThresholdParams::default` only, where the port has the numbers. |
| `types.rs: const ZERO` | not ported | The core never uses `Round::ZERO`. |
| `types.rs: enum CertificateError`, `types.rs: enum ValueOrigin`, `types.rs: enum ValuePayload`, `types.rs: struct ValueResponse` | not ported | Of the checks of certificates, of sync and of `core-consensus`; the core never uses them. |
| `types.rs: type Proposal`, `types.rs: type Validator`, `types.rs: type Vote` | not ported | Of `Context`: structs in the port (T2). |
| `types.rs: type PrivateKey`, `types.rs: type ProposalPart`, `types.rs: type PublicKey`, `types.rs: type SigningScheme`, `types.rs: type Timeouts` | not ported | Of keys, of the parts of a value and of the timers' durations; the core never uses them. |
| `types.rs: type Target` | not ported | Of the `Deref` of a signed message, which is read as the message itself. |

## Files that are not ported

| Crate | Files | Why |
|---|---|---|
| core-types | `error`, `height`, `height_params`, `proposal_part`, `ser`, `ser/borsh`, `signing`, `timeouts`, `utils/`, `validator_proof`, `vote_extension` | The core uses nothing of them but the traits `Height` and `Extension`, which the port has as `Height` and `Leaf` (T1). They are for signing, for the timers' durations, for the wire and for the host. |
| core-state-machine | `traces/` | The line module and macro exist without `debug`. The trace effect requires the feature (T7). |
| All four | `*_tests`, plus `lib` except in core-types | Modules, re-exports and tests. Of the aliases, those of `core-types` are compared; `Weight` is read as `VotingPower`. |

## Hunk ledger

These rows assign tags to both sides of each change. The ranges are `-upstream+port`, each a one-based start and a count. A zero count marks an insertion point.
The digest binds the tags and exact contents of both ranges (first 24 hex digits of SHA-256 of the Python representation). The gate recomputes the ranges and digests. A second edit inside an already tagged function needs a new review.

### Executable edits

Each row covers one non-equal interval in the normalized token comparison, including whole insertions and omissions. Read the reason with the function table above.
For the text of the changes run `python3 -I scripts/malachite/port_diff.py third_party/malachite/code/crates --show` and optionally append a name.

| Site and ranges | Tags | Digest | Review |
|---|---|---|---|
| `driver.rs: Driver::apply_commit_certificate -33,0+33,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `driver.rs: Driver::apply_commit_certificate -38,1+39,4` | [port, T1] | c969dd653108f76395d96c40 | Apply the host type and equality laws. `!=` → `. eq ( &` |
| `driver.rs: Driver::apply_commit_certificate -42,0+46,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::apply_commit_certificate -55,0+60,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `driver.rs: Driver::apply_commit_certificate -75,2+84,0` | [port, T1] | f1e2e73b341f7928324b20a1 | Apply the host type and equality laws. `round >` → ∅ |
| `driver.rs: Driver::apply_commit_certificate -81,0+88,6` | [port, T1] | 7655fa2ebd2e0607da101a9b | Apply the host type and equality laws. ∅ → `) . lt ( & round` |
| `driver.rs: Driver::apply_decide_on_sync -57,0+57,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::apply_decide_on_sync -66,2+67,2` | [port, T8] | ce08dfe7d977663eda6eafc5 | Expand control flow or make types explicit. `. ok_or_else` → `{ Some` |
| `driver.rs: Driver::apply_decide_on_sync -69,2+70,10` | [port, T8] | 6804f18296accf99f0b25233 | Expand control flow or make types explicit. `∣∣ {` → `certificate ) => certificate , None => return Err (` |
| `driver.rs: Driver::apply_decide_on_sync -78,5+87,1` | [port, T1] | 111ae3014fef814d4a9b3cb5 | Apply the host type and equality laws. `: value_id . clone (` → `}` |
| `driver.rs: Driver::apply_decide_on_sync -85,19+90,0` | [port, T7, T8] | 57da38b76d359df147d8188e | Omit debug-only work and Expand control flow or make types explicit. `} ) ? ; debug_assert_eq ! ( ce … ight mismatch" )` → ∅ |
| `driver.rs: Driver::apply_input -39,0+39,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::apply_input -44,1+45,7` | [port, T8] | 7e3240b4efe900d835c2c58f | Expand control flow or make types explicit. `?` → `{ Ok ( proposer ) => proposer` |
| `driver.rs: Driver::apply_input -53,0+60,12` | [port, T8] | db168bcdb3348547106f6123 | Expand control flow or make types explicit. ∅ → `, Err ( e ) => return Err ( e ) }` |
| `driver.rs: Driver::apply_input -67,0+86,3` | [port, T8] | 2b2be1f41beccbc66ae551e3 | Expand control flow or make types explicit. ∅ → `: & Ctx` |
| `driver.rs: Driver::apply_input -69,0+91,5` | [port, T8] | 83cf0cbbc4c1465bfc4eb267 | Expand control flow or make types explicit. ∅ → `: & Ctx :: Address` |
| `driver.rs: Driver::apply_input -71,0+98,5` | [port, T8] | 8b21a28dc98d54fab965597d | Expand control flow or make types explicit. ∅ → `: RoundState < Ctx >` |
| `driver.rs: Driver::apply_input -72,0+104,19` | [port, T8] | 24546133c7a21d85f8e62fc2 | Expand control flow or make types explicit. ∅ → `-> ( RoundState < Ctx > , ( St … ut < Ctx > > ) )` |
| `driver.rs: Driver::apply_new_round -47,1+47,4` | [port, T1] | b93c97a48469ab3ebe13d908 | Apply the host type and equality laws. `==` → `. eq ( &` |
| `driver.rs: Driver::apply_new_round -49,0+52,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::apply_polka_certificate -33,0+33,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `driver.rs: Driver::apply_polka_certificate -38,1+39,4` | [port, T1] | c969dd653108f76395d96c40 | Apply the host type and equality laws. `!=` → `. eq ( &` |
| `driver.rs: Driver::apply_polka_certificate -42,0+46,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::apply_polka_certificate -55,0+60,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `driver.rs: Driver::apply_polka_certificate -68,4+77,0` | [port, T1] | 89a93f24d17289ae9d1a6be6 | Apply the host type and equality laws. `certificate . round >` → ∅ |
| `driver.rs: Driver::apply_polka_certificate -76,0+81,8` | [port, T1] | 20c1eeb6f9f9900a15cccb68 | Apply the host type and equality laws. ∅ → `) . lt ( & certificate . round` |
| `driver.rs: Driver::apply_proposal -37,0+37,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `driver.rs: Driver::apply_proposal -42,1+43,3` | [port, T1] | c71e2bd2499081754f62739f | Apply the host type and equality laws. `!=` → `. eq (` |
| `driver.rs: Driver::apply_proposal -47,0+50,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::apply_proposal -61,0+65,4` | [port, T1] | 12c286c272d376ffbd9ee4c0 | Apply the host type and equality laws. ∅ → `( ) . clone` |
| `driver.rs: Driver::apply_timeout -31,0+31,5` | [port, T8] | 3b3c8da8ebd7a6d2f8f876b9 | Expand control flow or make types explicit. ∅ → `: RoundInput < Ctx >` |
| `driver.rs: Driver::apply_timeout -88,0+93,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::apply_timeout -98,1+104,19` | [port, T8] | 23073a46699da66d21fd51aa | Expand control flow or make types explicit. `?` → `{ Ok ( output ) => output , Er … turn Err ( e ) }` |
| `driver.rs: Driver::apply_timeout -134,0+158,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::apply_timeout -141,2+166,6` | [port, T8] | fdd931ee6c6a4644508393e5 | Expand control flow or make types explicit. `. is_none_or` → `{ None => true , Some` |
| `driver.rs: Driver::apply_timeout -144,1+173,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `driver.rs: Driver::apply_timeout -146,1+174,2` | [port, T8] | 6b410677de8b458cdbdbe5b5 | Expand control flow or make types explicit. `∣` → `) =>` |
| `driver.rs: Driver::apply_timeout -153,1+182,1` | [port, T8] | 79c0d8748507f0c833050c19 | Expand control flow or make types explicit. `)` → `}` |
| `driver.rs: Driver::apply_vote -33,0+33,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `driver.rs: Driver::apply_vote -38,1+39,3` | [port, T1] | c71e2bd2499081754f62739f | Apply the host type and equality laws. `!=` → `. eq (` |
| `driver.rs: Driver::apply_vote -43,0+46,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::apply_vote -57,0+61,4` | [port, T1] | 12c286c272d376ffbd9ee4c0 | Apply the host type and equality laws. ∅ → `( ) . clone` |
| `driver.rs: Driver::apply_vote -128,2+136,0` | [port, T8] | 634417eff26888a4d1859ea4 | Expand control flow or make types explicit. `Some (` → ∅ |
| `driver.rs: Driver::apply_vote -131,1+137,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `driver.rs: Driver::apply_vote -133,0+138,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::apply_vote -143,1+149,0` | [port, T8] | 1b61e5a19de123ee7fd9757b | Expand control flow or make types explicit. `else` → ∅ |
| `driver.rs: Driver::apply_vote -145,0+150,9` | [port, T8] | e73f87bc6bf22f7c8d4095f7 | Expand control flow or make types explicit. ∅ → `Some ( output ) => output , None =>` |
| `driver.rs: Driver::apply_vote -150,1+164,0` | [port, T8] | 2e026140da40fcc2529d6ee9 | Expand control flow or make types explicit. `;` → ∅ |
| `driver.rs: Driver::apply_vote -194,0+207,5` | [port, T1] | 52db542cdd71739f5a698fa2 | Apply the host type and equality laws. ∅ → `this_round . lt ( &` |
| `driver.rs: Driver::apply_vote -195,2+213,1` | [port, T1] | 95a5e92e35ffa166ec91883c | Apply the host type and equality laws. `> this_round` → `)` |
| `driver.rs: Driver::apply_vote -227,0+244,3` | [port, T8] | 6fbd948f7999beec34b55f9e | Expand control flow or make types explicit. ∅ → `matches ! (` |
| `driver.rs: Driver::apply_vote -228,1+248,1` | [port, T8] | ffdca0d4d621e56d6a8f5375 | Expand control flow or make types explicit. `==` → `,` |
| `driver.rs: Driver::apply_vote -232,0+252,1` | [port, T8] | c118b485a567805e7b42ccb4 | Expand control flow or make types explicit. ∅ → `)` |
| `driver.rs: Driver::decided_value -19,0+19,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::decided_value -28,2+29,2` | [port, T8] | cb304af6fb6b3c55595d8c92 | Expand control flow or make types explicit. `. map` → `{ Some` |
| `driver.rs: Driver::decided_value -31,1+32,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `driver.rs: Driver::decided_value -33,1+33,4` | [port, T8] | 7b585874d1725bdcbf43fc43 | Expand control flow or make types explicit. `∣` → `) => Some (` |
| `driver.rs: Driver::decided_value -48,0+51,4` | [port, T8] | 26f10a2d80a4e1f702a32f40 | Expand control flow or make types explicit. ∅ → `, None => None` |
| `driver.rs: Driver::decided_value -49,0+56,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `driver.rs: Driver::detect_vote_equivocation -1,0+1,32` | [port, T10] | bebde35949f83513b12d3a9d | Expose the evidence operation on the borrowed keeper. ∅ → `fn detect_vote_equivocation (  … ation ( vote ) }` |
| `driver.rs: Driver::ensure_precommit_round_certificate -67,3+67,2` | [port, T8] | 0602f386a46f616bcf18c571 | Expand control flow or make types explicit. `self . round_certificate` → `let e` |
| `driver.rs: Driver::ensure_precommit_round_certificate -71,2+70,0` | [port, T8] | 634417eff26888a4d1859ea4 | Expand control flow or make types explicit. `Some (` → ∅ |
| `driver.rs: Driver::ensure_precommit_round_certificate -92,0+89,8` | [port, T8] | 71258fe6dd1f6c5964187090 | Expand control flow or make types explicit. ∅ → `; self . round_certificate = Some ( e` |
| `driver.rs: Driver::fmt -1,83+1,0` | [port, T14] | c97fb293002034d6894b69de | See the omission and its reason above |
| `driver.rs: Driver::get_proposer -36,3+36,1` | [port, T8] | aaecab35306d8446f9b45065 | Expand control flow or make types explicit. `let proposer =` → `match` |
| `driver.rs: Driver::get_proposer -47,2+45,2` | [port, T8] | ce08dfe7d977663eda6eafc5 | Expand control flow or make types explicit. `. ok_or_else` → `{ Some` |
| `driver.rs: Driver::get_proposer -50,1+48,12` | [port, T8] | 4032393eb925b0f3ae60bbdb | Expand control flow or make types explicit. `∣∣` → `v ) => Ok ( v ) , None => Err (` |
| `driver.rs: Driver::get_proposer -62,6+71,1` | [port, T8] | eb8a66568bdd1f59ca9d2ac7 | Expand control flow or make types explicit. `? ; Ok ( proposer )` → `}` |
| `driver.rs: Driver::get_traces -1,27+1,0` | [port, T14] | 133355c579bec6c3737a1160 | See the omission and its reason above |
| `driver.rs: Driver::height -17,0+17,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `driver.rs: Driver::lift_vote_output -29,0+29,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `driver.rs: Driver::lift_vote_output -34,1+35,3` | [port, T1] | c71e2bd2499081754f62739f | Apply the host type and equality laws. `!=` → `. eq (` |
| `driver.rs: Driver::lift_vote_output -39,0+42,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -58,0+62,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::lift_vote_output -65,2+70,6` | [port, T8] | fdd931ee6c6a4644508393e5 | Expand control flow or make types explicit. `. is_none_or` → `{ None => true , Some` |
| `driver.rs: Driver::lift_vote_output -68,1+77,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `driver.rs: Driver::lift_vote_output -70,2+78,2` | [port, T8] | cddaea5dd511411176a2cd45 | Expand control flow or make types explicit. `∣ {` → `) =>` |
| `driver.rs: Driver::lift_vote_output -77,1+85,3` | [port, T1] | 1c9e7abeea396f9b204c73fe | Apply the host type and equality laws. `<` → `. lt (` |
| `driver.rs: Driver::lift_vote_output -82,0+92,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -89,1+100,4` | [port, T1] | 30b5e15dddb4299691582739 | Apply the host type and equality laws. `<` → `. lt ( &` |
| `driver.rs: Driver::lift_vote_output -95,0+109,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -97,1+112,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `driver.rs: Driver::lift_vote_output -100,0+117,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -101,1+119,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `driver.rs: Driver::lift_vote_output -111,0+128,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::lift_vote_output -118,2+136,6` | [port, T8] | fdd931ee6c6a4644508393e5 | Expand control flow or make types explicit. `. is_none_or` → `{ None => true , Some` |
| `driver.rs: Driver::lift_vote_output -121,1+143,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `driver.rs: Driver::lift_vote_output -123,2+144,2` | [port, T8] | cddaea5dd511411176a2cd45 | Expand control flow or make types explicit. `∣ {` → `) =>` |
| `driver.rs: Driver::lift_vote_output -130,1+151,3` | [port, T1] | 1c9e7abeea396f9b204c73fe | Apply the host type and equality laws. `<` → `. lt (` |
| `driver.rs: Driver::lift_vote_output -135,0+158,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -142,1+166,4` | [port, T1] | 30b5e15dddb4299691582739 | Apply the host type and equality laws. `<` → `. lt ( &` |
| `driver.rs: Driver::lift_vote_output -148,0+175,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -150,1+178,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `driver.rs: Driver::lift_vote_output -153,0+183,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -154,1+185,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `driver.rs: Driver::lift_vote_output -159,0+189,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::lift_vote_output -168,2+199,6` | [port, T8] | fdd931ee6c6a4644508393e5 | Expand control flow or make types explicit. `. is_none_or` → `{ None => true , Some` |
| `driver.rs: Driver::lift_vote_output -171,1+206,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `driver.rs: Driver::lift_vote_output -173,1+207,2` | [port, T8] | 6b410677de8b458cdbdbe5b5 | Expand control flow or make types explicit. `∣` → `) =>` |
| `driver.rs: Driver::lift_vote_output -190,1+225,0` | [port, T8] | dec970489abd21b0e9aea055 | Expand control flow or make types explicit. `&` → ∅ |
| `driver.rs: Driver::lift_vote_output -198,1+232,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `driver.rs: Driver::lift_vote_output -200,0+236,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `driver.rs: Driver::lift_vote_output -206,1+243,1` | [port, T8] | 79c0d8748507f0c833050c19 | Expand control flow or make types explicit. `)` → `}` |
| `driver.rs: Driver::move_to_height -102,4+102,5` | [port, T9] | 0f87011b86cea0fe3fb3e122 | Write out defaults, copies or vector construction. `vec ! [ ]` → `Vec :: new ( )` |
| `driver.rs: Driver::new -94,4+94,5` | [port, T9] | 0f87011b86cea0fe3fb3e122 | Write out defaults, copies or vector construction. `vec ! [ ]` → `Vec :: new ( )` |
| `driver.rs: Driver::pending_inputs -9,1+9,2` | [port, T9] | 8cc0913c602380d2e2038a27 | Write out defaults, copies or vector construction. `[` → `Vec <` |
| `driver.rs: Driver::pending_inputs -18,1+19,1` | [port, T9] | 28f8c685f58472226d012ec0 | Write out defaults, copies or vector construction. `]` → `>` |
| `driver.rs: Driver::pending_inputs -20,0+21,1` | [port, T9] | 1385f732d8d3c48df8e868d9 | Write out defaults, copies or vector construction. ∅ → `&` |
| `driver.rs: Driver::pending_inputs -23,4+25,0` | [port, T9] | 077ec73a5b5d4c5b1ff280cf | Write out defaults, copies or vector construction. `. as_ref ( )` → ∅ |
| `driver.rs: Driver::process -33,1+33,1` | [port, T8] | 8d84d071303dcb1f2c965a61 | Expand control flow or make types explicit. `round_output` → `applied` |
| `driver.rs: Driver::process -35,1+35,0` | [port, T8] | 214d16626559b004b2256104 | Expand control flow or make types explicit. `match` → ∅ |
| `driver.rs: Driver::process -42,1+41,6` | [port, T8] | 47066487f0c2569a3add2f66 | Expand control flow or make types explicit. `?` → `; let round_output = match applied` |
| `driver.rs: Driver::process -44,0+48,2` | [port, T8] | 85456d976d4dd010da0f2fa7 | Expand control flow or make types explicit. ∅ → `Ok (` |
| `driver.rs: Driver::process -48,0+54,1` | [port, T8] | c118b485a567805e7b42ccb4 | Expand control flow or make types explicit. ∅ → `)` |
| `driver.rs: Driver::process -51,3+58,0` | [port, T8] | cc03f7dd09358146bdfb53ca | Expand control flow or make types explicit. `None => return` → ∅ |
| `driver.rs: Driver::process -56,0+60,15` | [port, T8, T9] | 1bf43f445f16ebccbb91f7b8 | Expand control flow or make types explicit and write out defaults, copies or vector construction. ∅ → `None ) => { let none : Vec < Output < Ctx > > =` |
| `driver.rs: Driver::process -61,0+80,18` | [port, T8] | 1485a1fa65fa28c3f2b62ec9 | Expand control flow or make types explicit. ∅ → `; return Ok ( none ) ; } , Err ( e ) => return Err ( e` |
| `driver.rs: Driver::process -67,0+104,8` | [port, T8] | b817972988dfd4c337d12ff9 | Expand control flow or make types explicit. ∅ → `: Vec < Output < Ctx > >` |
| `driver.rs: Driver::process -68,4+113,5` | [port, T9] | 0f87011b86cea0fe3fb3e122 | Write out defaults, copies or vector construction. `vec ! [ ]` → `Vec :: new ( )` |
| `driver.rs: Driver::process -86,0+132,1` | [port, T8] | d89fdc1d05505d67a4be8d79 | Expand control flow or make types explicit. ∅ → `(` |
| `driver.rs: Driver::process -90,1+137,1` | [port, T8] | 11e94ee0c1f3b285338877a9 | Expand control flow or make types explicit. `is_empty` → `len` |
| `driver.rs: Driver::process -92,0+139,3` | [port, T8] | bf12a9e2f6321ce3d029c502 | Expand control flow or make types explicit. ∅ → `) == 0` |
| `driver.rs: Driver::process -97,5+147,1` | [port, T4] | 32f1724f056e312bdaa80794 | Leave the default behind during replacement. `core :: mem :: take` → `replace` |
| `driver.rs: Driver::process -108,0+154,6` | [port, T4, T9] | 21b94ac5e7e177adea246e60 | Leave the default behind during replacement and write out defaults, copies or vector construction. ∅ → `, Vec :: new ( )` |
| `driver.rs: Driver::process -111,0+163,7` | [port, T8] | 05a145a94f86fb093415c6b7 | Expand control flow or make types explicit. ∅ → `x in it : new_pending { let` |
| `driver.rs: Driver::process -116,9+175,0` | [port, T8] | 7d6abffeacaaf8fa93560d9a | Expand control flow or make types explicit. `in new_pending { if let Some ( output )` → ∅ |
| `driver.rs: Driver::process -126,0+176,3` | [port, T8] | 9cd0471a5def93333200af72 | Expand control flow or make types explicit. ∅ → `x ; match` |
| `driver.rs: Driver::process -134,1+187,0` | [port, T8] | 331b5cca4e77612b88017110 | Expand control flow or make types explicit. `?` → ∅ |
| `driver.rs: Driver::process -136,0+188,25` | [port, T8] | 5897145035a59f40ebf9f550 | Expand control flow or make types explicit. ∅ → `Err ( e ) => return Err ( e )  …  ( output ) ) =>` |
| `driver.rs: Driver::proposals_and_validities_for_round -12,2+12,2` | [port, T9] | 40baca9954bdc452a635ab2b | Write out defaults, copies or vector construction. `& [` → `Vec <` |
| `driver.rs: Driver::proposals_and_validities_for_round -22,1+22,1` | [port, T9] | 28f8c685f58472226d012ec0 | Write out defaults, copies or vector construction. `]` → `>` |
| `driver.rs: Driver::restore_precommits -28,0+28,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `driver.rs: Driver::restore_precommits -36,2+37,2` | [port, T8] | cb304af6fb6b3c55595d8c92 | Expand control flow or make types explicit. `. map` → `{ Some` |
| `driver.rs: Driver::restore_precommits -39,1+40,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `driver.rs: Driver::restore_precommits -41,1+41,2` | [port, T8] | 6b410677de8b458cdbdbe5b5 | Expand control flow or make types explicit. `∣` → `) =>` |
| `driver.rs: Driver::restore_precommits -48,3+49,18` | [port, T8, T9] | bbe43e743cd6ecc79f2e4e97 | Expand control flow or make types explicit and write out defaults, copies or vector construction. `) . unwrap_or_default` → `, None => { let r : Vec < Sign … > > = Vec :: new` |
| `driver.rs: Driver::restore_precommits -53,0+69,2` | [port, T9] | c4292d1e9885dfdc2253216e | Write out defaults, copies or vector construction. ∅ → `; r` |
| `driver.rs: Driver::restore_precommits -54,0+72,2` | [port, T8] | b58463cbcadadeb038028d81 | Expand control flow or make types explicit. ∅ → `} }` |
| `driver.rs: Driver::set_last_vote_cast -17,16+17,0` | [port, T11] | 956baff342ef1b275f1e7c69 | The precondition or invariant rules out this panic. `assert_eq ! ( vote . height ( ) , self . height ( ) ) ;` → ∅ |
| `driver.rs: Driver::store_precommit_any_round_certificate -14,2+14,0` | [port, T11] | 3623063d795ce0a153d00c2b | The precondition or invariant rules out this panic. `Some (` → ∅ |
| `driver.rs: Driver::store_precommit_any_round_certificate -17,1+15,0` | [port, T11] | 5346f7ae8196bbe47c60f676 | The precondition or invariant rules out this panic. `)` → ∅ |
| `driver.rs: Driver::store_precommit_any_round_certificate -27,4+24,2` | [port, T11] | 79c95d6c75fdba0a7603b9c7 | The precondition or invariant rules out this panic. `else { panic !` → `. unwrap` |
| `driver.rs: Driver::store_precommit_any_round_certificate -32,1+27,0` | [port, T11] | 7e928ec360e6c0b1b8c22a02 | The precondition or invariant rules out this panic. `"Missing the PrecommitAny votes for round {vote_round}"` → ∅ |
| `driver.rs: Driver::store_precommit_any_round_certificate -35,1+29,8` | [port, T8] | b018d59eaebee071c266db55 | Expand control flow or make types explicit. `}` → `let received = per_round . received_votes ( )` |
| `driver.rs: Driver::store_precommit_any_round_certificate -38,0+39,1` | [port, T9] | d3277050d348fdc1e4d670dc | Write out defaults, copies or vector construction. ∅ → `mut` |
| `driver.rs: Driver::store_precommit_any_round_certificate -48,3+50,3` | [port, T9] | 0ce5a5f8d6e367342eabd450 | Write out defaults, copies or vector construction. `per_round . received_votes` → `Vec :: new` |
| `driver.rs: Driver::store_precommit_any_round_certificate -53,0+55,13` | [port, T8] | 43a0836563942437c90a9a01 | Expand control flow or make types explicit. ∅ → `; let mut i : usize = 0 ; while i < received` |
| `driver.rs: Driver::store_precommit_any_round_certificate -54,1+69,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `driver.rs: Driver::store_precommit_any_round_certificate -57,7+72,6` | [port, T8] | cfdf7528638cfda44ce0da52 | Expand control flow or make types explicit. `. filter ( ∣ v ∣ v` → `{ if received [ i ]` |
| `driver.rs: Driver::store_precommit_any_round_certificate -72,1+86,2` | [port, T8] | 7b0d6bef115dcc5b21efb76f | Expand control flow or make types explicit. `)` → `{ precommits` |
| `driver.rs: Driver::store_precommit_any_round_certificate -74,1+89,8` | [port, T1, T9] | eeb85a3edfc049667bf93992 | Apply the host type and equality laws and write out defaults, copies or vector construction. `cloned` → `push ( received [ i ] . clone` |
| `driver.rs: Driver::store_precommit_any_round_certificate -77,3+99,0` | [port, T8] | 039fac1a12c27c3e35afffa3 | Expand control flow or make types explicit. `. collect (` → ∅ |
| `driver.rs: Driver::store_precommit_any_round_certificate -82,0+101,6` | [port, T8] | 8beb713255bcacdc07e0d27f | Expand control flow or make types explicit. ∅ → `} i += 1 ; }` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -18,0+18,1` | [port, T9] | d3277050d348fdc1e4d670dc | Write out defaults, copies or vector construction. ∅ → `mut` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -19,0+20,8` | [port, T9] | 88748975877ef0b3b14964cb | Write out defaults, copies or vector construction. ∅ → `: Vec < RoundSignature < Ctx > >` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -20,0+29,17` | [port, T8] | 0246f744daa32cb3b3d1085e | Expand control flow or make types explicit. ∅ → `Vec :: new ( ) ; let mut i : usize = 0 ; while i <` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -24,1+50,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -27,0+53,6` | [port, T8] | 2e5f4bb5f85236ed6970c344 | Expand control flow or make types explicit. ∅ → `{ let ps = & certificate` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -28,1+60,8` | [port, T8] | 74526b45f3691716e90e2e93 | Expand control flow or make types explicit. `map` → `polka_signatures [ i ] ; round_signatures . push` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -30,4+69,0` | [port, T8] | f80eccf91194c58383b6ac9c | Expand control flow or make types explicit. `∣ ps ∣ {` → ∅ |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -71,5+106,0` | [port, T8] | 395fc08527996a3afbaea526 | Expand control flow or make types explicit. `} ) . collect (` → ∅ |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -78,0+108,5` | [port, T8] | d0827c1bf0082f97259c8ebe | Expand control flow or make types explicit. ∅ → `i += 1 ; }` |
| `driver.rs: Driver::store_round_certificate_from_polka_certificate -95,0+130,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `driver.rs: Driver::store_skip_round_certificate -14,2+14,0` | [port, T11] | 3623063d795ce0a153d00c2b | The precondition or invariant rules out this panic. `Some (` → ∅ |
| `driver.rs: Driver::store_skip_round_certificate -17,1+15,0` | [port, T11] | 5346f7ae8196bbe47c60f676 | The precondition or invariant rules out this panic. `)` → ∅ |
| `driver.rs: Driver::store_skip_round_certificate -27,4+24,2` | [port, T11] | 79c95d6c75fdba0a7603b9c7 | The precondition or invariant rules out this panic. `else { panic !` → `. unwrap` |
| `driver.rs: Driver::store_skip_round_certificate -32,1+27,0` | [port, T11] | f72726318415d37269c3a6ad | The precondition or invariant rules out this panic. `"Missing the SkipRoundvotes for round {vote_round}"` → ∅ |
| `driver.rs: Driver::store_skip_round_certificate -34,2+28,0` | [port, T11] | 3d32339452e166f47ca4aad8 | The precondition or invariant rules out this panic. `; }` → ∅ |
| `driver.rs: Driver::store_skip_round_certificate -40,0+32,13` | [port, T5] | ce70aae8a987834244952d62 | Use the unique-key vector representation. ∅ → `: super :: super :: map :: VecSet < Ctx :: Address >` |
| `driver.rs: Driver::store_skip_round_certificate -41,1+46,7` | [port, T5] | 6905ceaac7c48f125432911b | Use the unique-key vector representation. `BTreeSet` → `super :: super :: map :: VecSet` |
| `driver.rs: Driver::store_skip_round_certificate -48,6+59,1` | [port, T9] | 7a958821f5952105b31f674b | Write out defaults, copies or vector construction. `skip_votes : Vec < _ >` → `received` |
| `driver.rs: Driver::store_skip_round_certificate -60,2+66,16` | [port, T9] | d304ba550ce293be356fe616 | Write out defaults, copies or vector construction. `. iter` → `; let mut skip_votes : Vec < S … > > = Vec :: new` |
| `driver.rs: Driver::store_skip_round_certificate -64,0+84,13` | [port, T8] | 43a0836563942437c90a9a01 | Expand control flow or make types explicit. ∅ → `; let mut i : usize = 0 ; while i < received` |
| `driver.rs: Driver::store_skip_round_certificate -65,1+98,1` | [port, T8] | 03e7aad5c676bfc655fabcd2 | Expand control flow or make types explicit. `filter` → `len` |
| `driver.rs: Driver::store_skip_round_certificate -67,3+100,3` | [port, T8] | dc862075b0caeeb6588ff2eb | Expand control flow or make types explicit. `∣ vote ∣` → `) { if` |
| `driver.rs: Driver::store_skip_round_certificate -74,1+107,4` | [port, T8] | 8dc4c8f355197f76cd1147e4 | Expand control flow or make types explicit. `vote` → `received [ i ]` |
| `driver.rs: Driver::store_skip_round_certificate -79,0+115,3` | [port, T1] | 5abe5cd36b41fe4deaa63981 | Apply the host type and equality laws. ∅ → `. clone (` |
| `driver.rs: Driver::store_skip_round_certificate -81,0+120,2` | [port, T8] | 4de735142d4d50933d553a60 | Expand control flow or make types explicit. ∅ → `{ skip_votes` |
| `driver.rs: Driver::store_skip_round_certificate -82,1+123,8` | [port, T1, T9] | eeb85a3edfc049667bf93992 | Apply the host type and equality laws and write out defaults, copies or vector construction. `cloned` → `push ( received [ i ] . clone` |
| `driver.rs: Driver::store_skip_round_certificate -85,3+133,0` | [port, T8] | 039fac1a12c27c3e35afffa3 | Expand control flow or make types explicit. `. collect (` → ∅ |
| `driver.rs: Driver::store_skip_round_certificate -90,0+135,6` | [port, T8] | 8beb713255bcacdc07e0d27f | Expand control flow or make types explicit. ∅ → `} i += 1 ; }` |
| `driver.rs: Driver::votes_mut -1,21+1,0` | [port, T14] | a679063e98315bb13e82d316 | See the omission and its reason above |
| `driver.rs: Driver::with_round_state -5,5+5,0` | [port, T8] | d0fd57d05322760c95fc77ed | Expand control flow or make types explicit. `> ( & mut self` → ∅ |
| `driver.rs: Driver::with_round_state -11,1+6,1` | [port, T8] | 15c382d02259da938430e5d2 | Expand control flow or make types explicit. `f` → `F` |
| `driver.rs: Driver::with_round_state -13,1+8,0` | [port, T8] | 04edfdfce8814f1066e847e1 | Expand control flow or make types explicit. `impl` → ∅ |
| `driver.rs: Driver::with_round_state -38,0+32,9` | [port, T8] | 19b297e97fdc836f9a719112 | Expand control flow or make types explicit. ∅ → `> ( & mut self , f : F` |
| `driver.rs: Driver::with_round_state -45,5+48,1` | [port, T4] | 32f1724f056e312bdaa80794 | Leave the default behind during replacement. `core :: mem :: take` → `replace` |
| `driver.rs: Driver::with_round_state -56,0+55,6` | [port, T4, T9] | 6f1830b97ed7971365ae36ed | Leave the default behind during replacement and write out defaults, copies or vector construction. ∅ → `, RoundState :: default ( )` |
| `mux.rs: find_non_value_threshold -34,0+34,11` | [port, T8, T9] | c76749d08eea4d941a045253 | Expand control flow or make types explicit and write out defaults, copies or vector construction. ∅ → `: Vec < VKOutput < ValueId < Ctx > > >` |
| `mux.rs: find_non_value_threshold -57,0+68,1` | [port, T8] | efe66aa0dedd4433b7b36607 | Expand control flow or make types explicit. ∅ → `;` |
| `mux.rs: find_non_value_threshold -75,0+87,1` | [port, T8] | efe66aa0dedd4433b7b36607 | Expand control flow or make types explicit. ∅ → `;` |
| `mux.rs: step_ge -1,0+1,24` | [port, T9] | 2ee7641744ab097e07d155aa | Write out defaults, copies or vector construction. ∅ → `fn step_ge ( a : Step , b : St … tep_rank ( b ) }` |
| `mux.rs: step_rank -1,0+1,44` | [port, T9] | 147a2e502d9acdc22647f833 | Write out defaults, copies or vector construction. ∅ → `fn step_rank ( s : Step ) -> u …  Commit => 4 } }` |
| `mux.rs: Driver::apply_commit_certificate_votes -26,1+26,20` | [port, T8] | e0ae18001cd3cc1e702717bf | Expand control flow or make types explicit. `for` → `let mut i : usize = 0 ; while  …  . len ( ) { let` |
| `mux.rs: Driver::apply_commit_certificate_votes -28,1+47,1` | [port, T8] | 8d069a145eb51b30ced1dc7a | Expand control flow or make types explicit. `in` → `=` |
| `mux.rs: Driver::apply_commit_certificate_votes -33,1+52,4` | [port, T8] | c7f38644d0d359410877babe | Expand control flow or make types explicit. `{` → `[ i ] ;` |
| `mux.rs: Driver::apply_commit_certificate_votes -37,0+59,3` | [port, T2] | 22e9828e8a1f09c4a658ae06 | Use the corresponding record field or constructor. ∅ → `new_precommit ( &` |
| `mux.rs: Driver::apply_commit_certificate_votes -40,3+65,1` | [port, T2] | eece8228dc65087617220150 | Use the corresponding record field or constructor. `. new_precommit (` → `,` |
| `mux.rs: Driver::apply_commit_certificate_votes -46,0+69,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `mux.rs: Driver::apply_commit_certificate_votes -106,1+133,1` | [port, T2] | 1a052d157b44997193211bec | Use the corresponding record field or constructor. `SignedVote` → `SignedMessage` |
| `mux.rs: Driver::apply_commit_certificate_votes -122,1+149,1` | [port, T8] | 31d1cc949fffe23cbb7d7d62 | Expand control flow or make types explicit. `_` → `out` |
| `mux.rs: Driver::apply_commit_certificate_votes -135,0+162,4` | [port, T8] | 848068e02441c43697374976 | Expand control flow or make types explicit. ∅ → `i += 1 ;` |
| `mux.rs: Driver::apply_polka_certificate_votes -26,3+26,3` | [port, T8] | ace3ceeab17a39ccaf16b02b | Expand control flow or make types explicit. `for signed_vote in` → `let votes =` |
| `mux.rs: Driver::apply_polka_certificate_votes -38,0+38,17` | [port, T8] | d1cbf01c1cf7d2081a788c0a | Expand control flow or make types explicit. ∅ → `; let mut i : usize = 0 ; while i < votes . len ( )` |
| `mux.rs: Driver::apply_polka_certificate_votes -40,1+57,13` | [port, T1, T8] | 86353fe608c425a2bf3e6884 | Apply the host type and equality laws and Expand control flow or make types explicit. `_` → `signed_vote = votes [ i ] . clone ( ) ; let out` |
| `mux.rs: Driver::apply_polka_certificate_votes -53,0+82,4` | [port, T8] | 848068e02441c43697374976 | Expand control flow or make types explicit. ∅ → `i += 1 ;` |
| `mux.rs: Driver::multiplex_proposal -5,1+5,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `mux.rs: Driver::multiplex_proposal -28,16+27,0` | [port, T11] | 321ad0deaa458edadcd4e38b | The precondition or invariant rules out this panic. `assert_eq ! ( self . height (  … . height ( ) ) ;` → ∅ |
| `mux.rs: Driver::multiplex_proposal -50,4+33,4` | [port, T1] | 1d44cd62e4ff29e4d7e3a7b3 | Apply the host type and equality laws. `== Round :: Nil` → `. is_nil ( )` |
| `mux.rs: Driver::multiplex_proposal -77,1+60,4` | [port, T1] | 30b5e15dddb4299691582739 | Apply the host type and equality laws. `<` → `. lt ( &` |
| `mux.rs: Driver::multiplex_proposal -83,0+69,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `mux.rs: Driver::multiplex_proposal -330,0+317,2` | [port, T1] | 8e6a2fe9872851b364f06a52 | Apply the host type and equality laws. ∅ → `step_ge (` |
| `mux.rs: Driver::multiplex_proposal -335,1+324,1` | [port, T1] | 8b47080516a56f1811c173c4 | Apply the host type and equality laws. `>=` → `,` |
| `mux.rs: Driver::multiplex_proposal -339,0+328,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `mux.rs: Driver::multiplex_step_change -5,1+5,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `mux.rs: Driver::multiplex_step_change -28,0+27,12` | [port, T9] | 366453d5d46454a08ecfcf8d | Write out defaults, copies or vector construction. ∅ → `: Vec < ( Round , RoundInput < Ctx > ) >` |
| `mux.rs: Driver::multiplex_step_change -44,0+55,13` | [port, T8] | a73e6f9e0a9ec9435138e0b3 | Expand control flow or make types explicit. ∅ → `; let mut i : usize = 0 ; while i < proposals` |
| `mux.rs: Driver::multiplex_step_change -45,1+69,1` | [port, T9] | 1e3c970c8adacbea0b80b93a | Write out defaults, copies or vector construction. `to_vec` → `len` |
| `mux.rs: Driver::multiplex_step_change -48,2+72,2` | [port, T8] | c0120a6337321d7aeddbd6e8 | Expand control flow or make types explicit. `; for` → `{ let` |
| `mux.rs: Driver::multiplex_step_change -55,1+79,2` | [port, T8] | be3349559c4aa7a930cd5b0f | Expand control flow or make types explicit. `in` → `= &` |
| `mux.rs: Driver::multiplex_step_change -57,1+82,4` | [port, T8] | c7f38644d0d359410877babe | Expand control flow or make types explicit. `{` → `[ i ] ;` |
| `mux.rs: Driver::multiplex_step_change -102,0+130,1` | [port, T8] | b4da1fce65c28c218c375d57 | Expand control flow or make types explicit. ∅ → `*` |
| `mux.rs: Driver::multiplex_step_change -167,0+196,4` | [port, T8] | 848068e02441c43697374976 | Expand control flow or make types explicit. ∅ → `i += 1 ;` |
| `mux.rs: Driver::multiplex_step_change -168,3+201,3` | [port, T8] | 0fb6c26663327ec4306a39be | Expand control flow or make types explicit. `for threshold in` → `let thresholds =` |
| `mux.rs: Driver::multiplex_step_change -179,0+212,17` | [port, T8] | f0d6abc3ff985eca2d4dc240 | Expand control flow or make types explicit. ∅ → `) ; let mut j : usize = 0 ; wh … resholds . len (` |
| `mux.rs: Driver::multiplex_step_change -189,1+239,8` | [port, T1] | 400761b96f6e7c7231edbffe | Apply the host type and equality laws. `threshold` → `thresholds [ j ] . clone ( )` |
| `mux.rs: Driver::multiplex_step_change -194,0+251,5` | [port, T8] | 29dc5b4ca901a9a926bd1ebb | Expand control flow or make types explicit. ∅ → `; j += 1 ;` |
| `mux.rs: Driver::multiplex_vote_threshold -5,1+5,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `mux.rs: Driver::multiplex_vote_threshold -130,2+129,0` | [port, T1] | 8ad3b37b4be45c5d97715c26 | Apply the host type and equality laws. `threshold_round >` → ∅ |
| `mux.rs: Driver::multiplex_vote_threshold -136,0+133,6` | [port, T1] | 48464903b6884177a0951369 | Apply the host type and equality laws. ∅ → `) . lt ( & threshold_round` |
| `mux.rs: Driver::store_and_multiplex_commit_certificate -21,14+21,0` | [port, T11] | f1fa318830d49af441b8012f | The precondition or invariant rules out this panic. `assert_eq ! ( self . height (  … ate . height ) ;` → ∅ |
| `mux.rs: Driver::store_and_multiplex_commit_certificate -112,2+98,0` | [port, T1] | a23cbd4bbf5fe6296973a117 | Apply the host type and equality laws. `certificate_round >` → ∅ |
| `mux.rs: Driver::store_and_multiplex_commit_certificate -118,0+102,6` | [port, T1] | 8093b699113179fa85a9e019 | Apply the host type and equality laws. ∅ → `) . lt ( & certificate_round` |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -28,14+28,0` | [port, T11] | f1fa318830d49af441b8012f | The precondition or invariant rules out this panic. `assert_eq ! ( self . height (  … ate . height ) ;` → ∅ |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -69,2+55,0` | [port, T1] | a23cbd4bbf5fe6296973a117 | Apply the host type and equality laws. `certificate_round >` → ∅ |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -75,0+59,6` | [port, T1] | 8093b699113179fa85a9e019 | Apply the host type and equality laws. ∅ → `) . lt ( & certificate_round` |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -94,2+84,0` | [port, T8] | 634417eff26888a4d1859ea4 | Expand control flow or make types explicit. `Some (` → ∅ |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -101,1+89,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -103,0+90,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -119,1+107,0` | [port, T8] | 1b61e5a19de123ee7fd9757b | Expand control flow or make types explicit. `else` → ∅ |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -121,0+108,18` | [port, T8] | efd66137f95e2d7c08713795 | Expand control flow or make types explicit. ∅ → `Some ( x ) => ( & x . 0 , x . 1 ) , None =>` |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -132,1+137,0` | [port, T8] | 2e026140da40fcc2529d6ee9 | Expand control flow or make types explicit. `;` → ∅ |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -145,1+149,4` | [port, T1] | b93c97a48469ab3ebe13d908 | Apply the host type and equality laws. `==` → `. eq ( &` |
| `mux.rs: Driver::store_and_multiplex_polka_certificate -154,0+161,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `mux.rs: Driver::store_and_multiplex_proposal -28,16+28,0` | [port, T11] | 7180dd251f4b5b23efc3cdde | The precondition or invariant rules out this panic. `assert_eq ! ( self . height (  … . height ( ) ) ;` → ∅ |
| `proposal_keeper.rs: EvidenceMap::add -25,23+25,1` | [port, T7, T8] | 0564c0c4688c05d7291d5499 | Omit debug-only work and Expand control flow or make types explicit. `debug_assert_eq ! ( existing . … e ( evidence ) =` → `match` |
| `proposal_keeper.rs: EvidenceMap::add -52,1+30,1` | [port, T6] | 7cbb7cf5c8c547d3cbc2d6a6 | Find the same entry and update by index or reinsert. `get_mut` → `remove` |
| `proposal_keeper.rs: EvidenceMap::add -61,0+39,6` | [port, T6] | 41242691dd01e15a3ff23c9b | Find the same entry and update by index or reinsert. ∅ → `Some ( evidence ) => {` |
| `proposal_keeper.rs: EvidenceMap::add -62,0+46,7` | [port, T6] | 7f4e04b919900f065de3a400 | Find the same entry and update by index or reinsert. ∅ → `mut evidence = evidence ; let mut` |
| `proposal_keeper.rs: EvidenceMap::add -64,0+55,13` | [port, T8] | 91e0b7f045aa44ca41622e05 | Expand control flow or make types explicit. ∅ → `false ; let mut i : usize = 0 ; while i <` |
| `proposal_keeper.rs: EvidenceMap::add -66,1+70,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `proposal_keeper.rs: EvidenceMap::add -69,4+73,5` | [port, T8] | 91b2fe02e94ba1185a0dd672 | Expand control flow or make types explicit. `. any ( ∣` → `&& ! already_exists { let` |
| `proposal_keeper.rs: EvidenceMap::add -78,2+83,10` | [port, T8] | 7d3bbc4e762544c75d2b74a0 | Expand control flow or make types explicit. `∣ {` → `= & evidence [ i ] ; let here =` |
| `proposal_keeper.rs: EvidenceMap::add -83,2+96,3` | [port, T1] | ced5942af517ce602e9686c7 | Apply the host type and equality laws. `message ==` → `eq ( &` |
| `proposal_keeper.rs: EvidenceMap::add -88,0+102,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `proposal_keeper.rs: EvidenceMap::add -91,2+106,3` | [port, T1] | ced5942af517ce602e9686c7 | Apply the host type and equality laws. `message ==` → `eq ( &` |
| `proposal_keeper.rs: EvidenceMap::add -96,0+112,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `proposal_keeper.rs: EvidenceMap::add -101,2+118,3` | [port, T1] | ced5942af517ce602e9686c7 | Apply the host type and equality laws. `message ==` → `eq ( &` |
| `proposal_keeper.rs: EvidenceMap::add -106,0+124,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `proposal_keeper.rs: EvidenceMap::add -109,2+128,3` | [port, T1] | ced5942af517ce602e9686c7 | Apply the host type and equality laws. `message ==` → `eq ( &` |
| `proposal_keeper.rs: EvidenceMap::add -115,1+135,0` | [port, T1, T8] | 6331157e427262c1ccd72c76 | Apply the host type and equality laws and Expand control flow or make types explicit. `}` → ∅ |
| `proposal_keeper.rs: EvidenceMap::add -118,1+137,27` | [port, T8] | 4b1f83bbfde7c521406d84a2 | Expand control flow or make types explicit. `if` → `already_exists = here ; i += 1 … t retained = ! (` |
| `proposal_keeper.rs: EvidenceMap::add -128,0+173,4` | [port, T8] | ae3b7f0c9c02e0cb036d0ad4 | Expand control flow or make types explicit. ∅ → `) ; if retained` |
| `proposal_keeper.rs: EvidenceMap::add -129,4+178,0` | [port, T8] | 25d49adc855a0c2c88397842 | Expand control flow or make types explicit. `return false ; }` → ∅ |
| `proposal_keeper.rs: EvidenceMap::add -145,2+190,0` | [port, T8] | 4cb248fbb6296919edeb0fcd | Expand control flow or make types explicit. `else {` → ∅ |
| `proposal_keeper.rs: EvidenceMap::add -153,0+196,14` | [port, T6] | 49ef701f1074274199097af6 | Find the same entry and update by index or reinsert. ∅ → `address , evidence ) ; retaine …  { let address =` |
| `proposal_keeper.rs: EvidenceMap::add -162,4+219,23` | [port, T9] | d644b796d1ec220c74b5b6cc | Write out defaults, copies or vector construction. `, vec ! [` → `; let mut evidence : Vec < Dou … vidence . push (` |
| `proposal_keeper.rs: EvidenceMap::add -171,1+247,0` | [port, T9] | 08d1aea58d34e57b543b7cd5 | Write out defaults, copies or vector construction. `]` → ∅ |
| `proposal_keeper.rs: EvidenceMap::add -174,1+249,11` | [port, T6] | 34303a30ac4104cc7203a28a | Find the same entry and update by index or reinsert. `}` → `self . map . insert ( address , evidence ) ;` |
| `proposal_keeper.rs: EvidenceMap::add -177,0+262,2` | [port, T8] | b58463cbcadadeb038028d81 | Expand control flow or make types explicit. ∅ → `} }` |
| `proposal_keeper.rs: EvidenceMap::is_empty -14,1+14,3` | [port, T5] | 9fcb2d91a10271cb2bd0af1b | Use the unique-key vector representation. `is_empty` → `entries . len` |
| `proposal_keeper.rs: EvidenceMap::is_empty -17,0+19,2` | [port, T9] | dd42e3cec86a3bbc5776064a | Write out defaults, copies or vector construction. ∅ → `== 0` |
| `proposal_keeper.rs: EvidenceMap::iter -1,38+1,0` | [port, T14] | 9cdd16130e2d55b41a00b2f4 | See the omission and its reason above |
| `proposal_keeper.rs: EvidenceMap::len -14,0+14,2` | [port, T5] | e7341ed7072c1f3015f263c3 | Use the unique-key vector representation. ∅ → `entries .` |
| `proposal_keeper.rs: EvidenceMap::new -8,1+8,5` | [port, T5, T9] | af183ccc7584e5eeb7b9e02c | Use the unique-key vector representation and write out defaults, copies or vector construction. `Self` → `EvidenceMap { map : VecMap` |
| `proposal_keeper.rs: EvidenceMap::new -10,1+14,1` | [port, T5, T9] | b9987bae58713c72d16484b3 | Use the unique-key vector representation and write out defaults, copies or vector construction. `default` → `new` |
| `proposal_keeper.rs: EvidenceMap::new -14,0+18,1` | [port, T5, T9] | b186df39c72b7bb2cc2b333c | Use the unique-key vector representation and write out defaults, copies or vector construction. ∅ → `}` |
| `proposal_keeper.rs: EvidenceMap (borrowed)::into_iter -1,18+1,0` | [port, T14] | 65180e3911e145ff1c9adf7c | See the omission and its reason above |
| `proposal_keeper.rs: EvidenceMap (owned)::into_iter -1,18+1,0` | [port, T14] | 85a9daa230e31760f9dc44a1 | See the omission and its reason above |
| `proposal_keeper.rs: PerRound::add -53,1+53,1` | [port, T6] | 4acc026e19278e97f86ca6ae | Find the same entry and update by index or reinsert. `proposal_validity_mut` → `proposal_place` |
| `proposal_keeper.rs: PerRound::add -61,1+61,1` | [port, T6] | 4112fc578834323ab8790031 | Find the same entry and update by index or reinsert. `existing_validity` → `i` |
| `proposal_keeper.rs: PerRound::add -64,0+64,4` | [port, T6] | 84cb7e1fbcc0439baf91c4ea | Find the same entry and update by index or reinsert. ∅ → `{ let existing_validity =` |
| `proposal_keeper.rs: PerRound::add -71,1+75,8` | [port, T6] | fbfb2d422d85af58d6cfd298 | Find the same entry and update by index or reinsert. `existing_validity` → `self . proposals [ i ] . 1` |
| `proposal_keeper.rs: PerRound::add -75,0+86,22` | [port, T6] | f27614c7ffed1c202c53d0e1 | Find the same entry and update by index or reinsert. ∅ → `; let p = self . proposals [ i … posals . set ( i` |
| `proposal_keeper.rs: PerRound::add -76,0+109,8` | [port, T6] | 6aa73c14cbf7f31066f22aae | Find the same entry and update by index or reinsert. ∅ → `( p , existing_validity ) ) ; }` |
| `proposal_keeper.rs: PerRound::check_equivocation -40,1+40,1` | [port, T11] | 3e471277199b7642e287a392 | The precondition or invariant rules out this panic. `expect` → `unwrap` |
| `proposal_keeper.rs: PerRound::check_equivocation -42,1+42,0` | [port, T11] | 33c494dc3da8e6e92710176a | The precondition or invariant rules out this panic. `"at least one proposal should exist"` → ∅ |
| `proposal_keeper.rs: PerRound::check_equivocation -49,0+48,17` | [fix F2] | 848bce5426f94bf0aeb90520 | See the separately identified fix. ∅ → `if existing . eq ( & proposal  … lt :: Stored ; }` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -22,0+22,11` | [port, T8] | c286364c71bdf244013a8d0e | Expand control flow or make types explicit. ∅ → `let mut i : usize = 0 ; while i <` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -26,1+37,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -29,4+40,2` | [port, T8] | 40da1e43677f2b28cd089319 | Expand control flow or make types explicit. `. any ( ∣` → `{ let` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -38,1+47,10` | [port, T8] | 7584785fc695c4a3aa9809b3 | Expand control flow or make types explicit. `∣` → `= & self . proposals [ i ] ; if` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -41,2+59,3` | [port, T8] | b5dba29e9717542ce3c555ee | Expand control flow or make types explicit. `message ==` → `eq ( &` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -46,0+65,1` | [port, T8] | c118b485a567805e7b42ccb4 | Expand control flow or make types explicit. ∅ → `)` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -51,1+71,4` | [port, T8] | 557ecd6f2fe69e8473b90559 | Expand control flow or make types explicit. `)` → `{ return true ;` |
| `proposal_keeper.rs: PerRound::contains_message_with_validity -53,0+76,7` | [port, T8] | c8bccfcef1aec0bfab913e85 | Expand control flow or make types explicit. ∅ → `i += 1 ; } false }` |
| `proposal_keeper.rs: PerRound::default -1,0+1,18` | [port, T9] | 6737d107ae6a82a5d6c8b349 | Write out defaults, copies or vector construction. ∅ → `fn default ( ) -> Self { PerRo … c :: new ( ) } }` |
| `proposal_keeper.rs: PerRound::get_first_proposal -17,0+17,1` | [port, T8] | 7288aea5e2c50ec2e2956e1d | Expand control flow or make types explicit. ∅ → `if` |
| `proposal_keeper.rs: PerRound::get_first_proposal -21,1+22,1` | [port, T8] | d755f338866a824ffb6b2870 | Expand control flow or make types explicit. `first` → `len` |
| `proposal_keeper.rs: PerRound::get_first_proposal -24,0+25,7` | [port, T8] | f58d0defb4c8adfb4109af69 | Expand control flow or make types explicit. ∅ → `> 0 { Some ( & self` |
| `proposal_keeper.rs: PerRound::get_first_proposal -25,10+33,6` | [port, T8] | dbe0bc9f4d87557ad44ff3ca | Expand control flow or make types explicit. `map ( ∣ ( p , _ ) ∣ p` → `proposals [ 0 ] . 0` |
| `proposal_keeper.rs: PerRound::get_first_proposal -37,0+41,5` | [port, T8] | d55dd4e840147e4dd8231070 | Expand control flow or make types explicit. ∅ → `else { None } }` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -28,0+28,11` | [port, T8] | c286364c71bdf244013a8d0e | Expand control flow or make types explicit. ∅ → `let mut i : usize = 0 ; while i <` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -32,1+43,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -35,0+46,3` | [port, T8] | f8c7527e43cd1519ce7562e2 | Expand control flow or make types explicit. ∅ → `{ if self` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -36,10+50,4` | [port, T8] | 68f178e2e5d07f90d10a1dc0 | Expand control flow or make types explicit. `find ( ∣ ( proposal , _ ) ∣ proposal` → `proposals [ i ]` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -47,1+55,1` | [port, T8] | 72e74bcdc38da3ed4e468999 | Expand control flow or make types explicit. `value` → `0.value` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -54,1+62,4` | [port, T1] | b93c97a48469ab3ebe13d908 | Apply the host type and equality laws. `==` → `. eq ( &` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -57,0+68,13` | [port, T8] | ed5d4edd508f3409c2c62666 | Expand control flow or make types explicit. ∅ → `{ return Some ( & self . proposals [ i ] ) ;` |
| `proposal_keeper.rs: PerRound::get_first_proposal_and_validity -58,0+82,7` | [port, T8] | a80d987fdbdf0fb562927eae | Expand control flow or make types explicit. ∅ → `i += 1 ; } None }` |
| `proposal_keeper.rs: PerRound::get_proposals_and_validities -9,1+9,2` | [port, T9] | 8cc0913c602380d2e2038a27 | Write out defaults, copies or vector construction. `[` → `Vec <` |
| `proposal_keeper.rs: PerRound::get_proposals_and_validities -18,1+19,1` | [port, T9] | 28f8c685f58472226d012ec0 | Write out defaults, copies or vector construction. `]` → `>` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -2,1+2,1` | [port, T6] | 4acc026e19278e97f86ca6ae | Find the same entry and update by index or reinsert. `proposal_validity_mut` → `proposal_place` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -5,1+5,0` | [port, T6] | 49129c57a5a257c430aa7ae1 | Find the same entry and update by index or reinsert. `mut` → ∅ |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -19,3+18,1` | [port, T6] | fd1860c22b5e7140c3c6a52f | Find the same entry and update by index or reinsert. `& mut Validity` → `usize` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -24,0+21,11` | [port, T6] | 3ee46b74c3d2958138fe8749 | Find the same entry and update by index or reinsert. ∅ → `let mut i : usize = 0 ; while i <` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -28,1+36,1` | [port, T6] | 5ec731ac23ab7b34914e3a31 | Find the same entry and update by index or reinsert. `iter_mut` → `len` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -31,0+39,3` | [port, T6] | 2eacb3e9d08915cc08f19e8d | Find the same entry and update by index or reinsert. ∅ → `{ if self` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -32,1+43,6` | [port, T6] | 7be2e5851d58de3aa13ddeca | Find the same entry and update by index or reinsert. `find` → `proposals [ i ] . 0.eq` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -34,11+50,1` | [port, T6] | cc7734ee4913ae7b6de9809a | Find the same entry and update by index or reinsert. `∣ ( p , _ ) ∣ p . message ==` → `&` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -49,2+55,3` | [port, T6] | d83a524228854c09f3004080 | Find the same entry and update by index or reinsert. `. map` → `{ return Some` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -52,5+59,1` | [port, T6] | 5bfb1962de90acbeb18e5990 | Find the same entry and update by index or reinsert. `∣ ( _ , v` → `i` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -58,3+61,1` | [port, T6] | d973f3e10dcec8a495bae0de | Find the same entry and update by index or reinsert. `∣ v )` → `;` |
| `proposal_keeper.rs: PerRound::proposal_validity_mut -62,0+63,7` | [port, T6] | 76ea18d70ec89284846b437f | Find the same entry and update by index or reinsert. ∅ → `i += 1 ; } None }` |
| `proposal_keeper.rs: PerRound::update_validity -14,2+14,0` | [port, T6] | 7cbd24e39cd79e8a39580747 | Find the same entry and update by index or reinsert. `& mut` → ∅ |
| `proposal_keeper.rs: PerRound::update_validity -22,0+20,2` | [port, T6] | 644bad953497ad2bb1ab6120 | Find the same entry and update by index or reinsert. ∅ → `-> Validity` |
| `proposal_keeper.rs: PerRound::update_validity -23,9+23,0` | [port, T9] | 70654ebd57d2b0a1b4e4f169 | Write out defaults, copies or vector construction. `use Validity :: { Invalid , Valid } ;` → ∅ |
| `proposal_keeper.rs: PerRound::update_validity -34,1+25,0` | [port, T9] | 330825b053aaafa6310e06e0 | Write out defaults, copies or vector construction. `&` → ∅ |
| `proposal_keeper.rs: PerRound::update_validity -37,1+27,0` | [port, T9] | 330825b053aaafa6310e06e0 | Write out defaults, copies or vector construction. `&` → ∅ |
| `proposal_keeper.rs: PerRound::update_validity -42,0+31,2` | [port, T9] | 54c36c1a2e433efdff9cf058 | Write out defaults, copies or vector construction. ∅ → `Validity ::` |
| `proposal_keeper.rs: PerRound::update_validity -44,0+35,2` | [port, T9] | 54c36c1a2e433efdff9cf058 | Write out defaults, copies or vector construction. ∅ → `Validity ::` |
| `proposal_keeper.rs: PerRound::update_validity -47,3+40,0` | [port, T6] | 292c1cca0e039c6ed81ff49a | Find the same entry and update by index or reinsert. `* current =` → ∅ |
| `proposal_keeper.rs: PerRound::update_validity -53,0+43,2` | [port, T9] | 54c36c1a2e433efdff9cf058 | Write out defaults, copies or vector construction. ∅ → `Validity ::` |
| `proposal_keeper.rs: PerRound::update_validity -55,0+47,2` | [port, T9] | 54c36c1a2e433efdff9cf058 | Write out defaults, copies or vector construction. ∅ → `Validity ::` |
| `proposal_keeper.rs: PerRound::update_validity -58,0+52,1` | [port, T6] | 7dfb77dc1786c783eb385162 | Find the same entry and update by index or reinsert. ∅ → `current` |
| `proposal_keeper.rs: PerRound::update_validity -61,0+56,1` | [port, T6] | 7dfb77dc1786c783eb385162 | Find the same entry and update by index or reinsert. ∅ → `current` |
| `proposal_keeper.rs: PerRound::verify_same_validator -29,30+29,0` | [port, T11] | 32125ee69c2eff9457d2e610 | The precondition or invariant rules out this panic. `assert_eq ! ( first . validato … _address ( ) ) ;` → ∅ |
| `proposal_keeper.rs: ProposalKeeper::all_rounds -1,23+1,0` | [port, T14] | a4ed8e56d69e8f8084120a9e | See the omission and its reason above |
| `proposal_keeper.rs: ProposalKeeper::get_proposal_and_validity_for_round_and_value -32,0+32,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `proposal_keeper.rs: ProposalKeeper::get_proposal_and_validity_for_round_and_value -41,2+42,2` | [port, T8] | f7dac6d563ddb8c42b3e01c3 | Expand control flow or make types explicit. `. and_then` → `{ Some` |
| `proposal_keeper.rs: ProposalKeeper::get_proposal_and_validity_for_round_and_value -44,1+45,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `proposal_keeper.rs: ProposalKeeper::get_proposal_and_validity_for_round_and_value -46,1+46,2` | [port, T8] | 6b410677de8b458cdbdbe5b5 | Expand control flow or make types explicit. `∣` → `) =>` |
| `proposal_keeper.rs: ProposalKeeper::get_proposal_and_validity_for_round_and_value -53,1+54,4` | [port, T8] | 53aa0af677b04b192e602e68 | Expand control flow or make types explicit. `)` → `, None => None` |
| `proposal_keeper.rs: ProposalKeeper::get_proposal_and_validity_for_round_and_value -55,0+59,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -12,2+12,2` | [port, T9] | 40baca9954bdc452a635ab2b | Write out defaults, copies or vector construction. `& [` → `Vec <` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -22,1+22,1` | [port, T9] | 28f8c685f58472226d012ec0 | Write out defaults, copies or vector construction. `]` → `>` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -24,0+24,23` | [port, T9] | e66bdec00398df249994be05 | Write out defaults, copies or vector construction. ∅ → `let mut out : Vec < ( SignedPr …  new ( ) ; match` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -33,0+56,11` | [port, T8] | 35197330953870564e49efdb | Expand control flow or make types explicit. ∅ → `{ Some ( round_info ) => { let ps = round_info` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -34,1+68,1` | [port, T8] | 9a4c11d444857158f92c28a2 | Expand control flow or make types explicit. `map` → `get_proposals_and_validities` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -36,3+70,0` | [port, T8] | 9320cb531298e2c070e82b41 | Expand control flow or make types explicit. `PerRound :: get_proposals_and_validities` → ∅ |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -40,0+71,13` | [port, T8] | d37e7aaf9099a228a44b737a | Expand control flow or make types explicit. ∅ → `; let mut i : usize = 0 ; while i < ps` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -41,1+85,1` | [port, T8] | 669e87757c22bc63f93b4eef | Expand control flow or make types explicit. `unwrap_or` → `len` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -43,1+87,8` | [port, T9] | 0f8f9f7757154c99b127ca46 | Write out defaults, copies or vector construction. `&` → `) { out . push ( ( ps` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -45,0+96,1` | [port, T9] | ce011b1b95b32eca766d81c1 | Write out defaults, copies or vector construction. ∅ → `i` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -46,0+98,3` | [port, T9] | 82b0b6f956b2fa48a7c31640 | Write out defaults, copies or vector construction. ∅ → `. 0.clone (` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -47,0+102,14` | [port, T9] | 2915666d7405fb7c32e28b53 | Write out defaults, copies or vector construction. ∅ → `, ps [ i ] . 1 ) ) ; i += 1 ;` |
| `proposal_keeper.rs: ProposalKeeper::get_proposals_and_validities_for_round -48,0+117,7` | [port, T8] | b79fe6f74ad1104037c642ed | Expand control flow or make types explicit. ∅ → `} , None => } out }` |
| `proposal_keeper.rs: ProposalKeeper::new -8,1+8,5` | [port, T5, T9] | fb3b4fa2b113986526433fa8 | Use the unique-key vector representation and write out defaults, copies or vector construction. `Self` → `ProposalKeeper { per_round : VecMap` |
| `proposal_keeper.rs: ProposalKeeper::new -10,1+14,9` | [port, T5, T9] | 4fe6eaf132b43ee6b9b9c9c7 | Use the unique-key vector representation and write out defaults, copies or vector construction. `default` → `new ( ) , evidence : EvidenceMap :: new` |
| `proposal_keeper.rs: ProposalKeeper::new -14,0+26,1` | [port, T5, T9] | b186df39c72b7bb2cc2b333c | Use the unique-key vector representation and write out defaults, copies or vector construction. ∅ → `}` |
| `proposal_keeper.rs: ProposalKeeper::record_evidence -25,47+25,0` | [port, T12] | c7345475184756bab9f62e13 | Remove logging temporaries. `let height = conflicting . hei … ; let retained =` → ∅ |
| `proposal_keeper.rs: ProposalKeeper::record_evidence -82,4+35,0` | [port, T12] | 6036a2ae2fdb8ed8111a0ccc | Remove logging temporaries. `; if retained {` → ∅ |
| `proposal_keeper.rs: ProposalKeeper::record_evidence -87,2+36,0` | [port, T12] | a5186961095cd705692e3682 | Remove logging temporaries. `retained }` → ∅ |
| `proposal_keeper.rs: ProposalKeeper::store_proposal -25,6+25,3` | [port, T6] | c8685d388ff21f2c89f5900b | Find the same entry and update by index or reinsert. `self . per_round . entry (` → `let round =` |
| `proposal_keeper.rs: ProposalKeeper::store_proposal -36,0+33,14` | [port, T6, T8] | 321f3c93b1bd78cd6df20c70 | Find the same entry and update by index or reinsert and Expand control flow or make types explicit. ∅ → `; let mut per_round = match se … remove ( & round` |
| `proposal_keeper.rs: ProposalKeeper::store_proposal -37,2+48,13` | [port, T8, T9] | 7ad80d163d55358e09081fcd | Expand control flow or make types explicit and write out defaults, copies or vector construction. `. or_default` → `{ Some ( p ) => p , None => PerRound :: default` |
| `proposal_keeper.rs: ProposalKeeper::store_proposal -41,0+63,14` | [port, T6] | eea545928c07683d8d860234 | Find the same entry and update by index or reinsert. ∅ → `} ; self . per_round . insert  … nd ) ; per_round` |
| `proposal_keeper.rs: ProposalKeeper::take_evidence -14,5+14,1` | [port, T4] | 32f1724f056e312bdaa80794 | Leave the default behind during replacement. `core :: mem :: take` → `replace` |
| `proposal_keeper.rs: ProposalKeeper::take_evidence -25,0+21,6` | [port, T4] | 10d664b8e02adbc1ca44af5e | Leave the default behind during replacement. ∅ → `, EvidenceMap :: new ( )` |
| `proposal_keeper.rs: type IntoIter (borrowed) -1,25+1,0` | [port, T14] | e5dd30e944005f96c8cc5c86 | See the omission and its reason above |
| `proposal_keeper.rs: type IntoIter (owned) -1,23+1,0` | [port, T14] | a672c88c2f8b2f867f09e13a | See the omission and its reason above |
| `proposal_keeper.rs: type Item (borrowed) -1,18+1,0` | [port, T14] | eb41153a40e8327ca67f7246 | See the omission and its reason above |
| `proposal_keeper.rs: type Item (owned) -1,16+1,0` | [port, T14] | c14c1aac8555ea119fbb1753 | See the omission and its reason above |
| `count.rs: VoteCount::new -20,1+20,1` | [port, T5] | b3bdb9840c90b213c484342f | Use the unique-key vector representation. `BTreeSet` → `VecSet` |
| `evidence.rs: matches_vote -1,0+1,108` | [port, T1] | ad5e48ef3f4c33405dfcf477 | Apply the host type and equality laws. ∅ → `fn matches_vote < Ctx > ( x :  …  . signature ) }` |
| `evidence.rs: EvidenceMap::add -23,23+23,1` | [port, T7, T8] | 0564c0c4688c05d7291d5499 | Omit debug-only work and Expand control flow or make types explicit. `debug_assert_eq ! ( existing . … e ( evidence ) =` → `match` |
| `evidence.rs: EvidenceMap::add -50,1+28,1` | [port, T6] | 7cbb7cf5c8c547d3cbc2d6a6 | Find the same entry and update by index or reinsert. `get_mut` → `remove` |
| `evidence.rs: EvidenceMap::add -59,0+37,6` | [port, T6] | 41242691dd01e15a3ff23c9b | Find the same entry and update by index or reinsert. ∅ → `Some ( evidence ) => {` |
| `evidence.rs: EvidenceMap::add -60,0+44,7` | [port, T6] | 7f4e04b919900f065de3a400 | Find the same entry and update by index or reinsert. ∅ → `mut evidence = evidence ; let mut` |
| `evidence.rs: EvidenceMap::add -62,0+53,13` | [port, T8] | 91e0b7f045aa44ca41622e05 | Expand control flow or make types explicit. ∅ → `false ; let mut i : usize = 0 ; while i <` |
| `evidence.rs: EvidenceMap::add -64,1+68,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `evidence.rs: EvidenceMap::add -67,4+71,5` | [port, T8] | 91b2fe02e94ba1185a0dd672 | Expand control flow or make types explicit. `. any ( ∣` → `&& ! already_exists { let` |
| `evidence.rs: EvidenceMap::add -76,2+81,12` | [port, T1, T8] | fcce45cbda3b5adf743b07b9 | Apply the host type and equality laws and Expand control flow or make types explicit. `∣ {` → `= & evidence [ i ] ; let here = ( matches_vote` |
| `evidence.rs: EvidenceMap::add -80,1+95,1` | [port, T1] | 64801119e5d4fef1e8e71735 | Apply the host type and equality laws. `==` → `,` |
| `evidence.rs: EvidenceMap::add -83,0+98,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `evidence.rs: EvidenceMap::add -84,0+100,2` | [port, T1] | 45fc69eabe8b1a991ca5f095 | Apply the host type and equality laws. ∅ → `matches_vote (` |
| `evidence.rs: EvidenceMap::add -85,1+103,1` | [port, T1] | 64801119e5d4fef1e8e71735 | Apply the host type and equality laws. `==` → `,` |
| `evidence.rs: EvidenceMap::add -89,0+107,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `evidence.rs: EvidenceMap::add -91,0+110,2` | [port, T1] | 45fc69eabe8b1a991ca5f095 | Apply the host type and equality laws. ∅ → `matches_vote (` |
| `evidence.rs: EvidenceMap::add -92,1+113,1` | [port, T1] | 64801119e5d4fef1e8e71735 | Apply the host type and equality laws. `==` → `,` |
| `evidence.rs: EvidenceMap::add -95,0+116,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `evidence.rs: EvidenceMap::add -96,0+118,2` | [port, T1] | 45fc69eabe8b1a991ca5f095 | Apply the host type and equality laws. ∅ → `matches_vote (` |
| `evidence.rs: EvidenceMap::add -97,1+121,1` | [port, T1] | 64801119e5d4fef1e8e71735 | Apply the host type and equality laws. `==` → `,` |
| `evidence.rs: EvidenceMap::add -101,0+125,10` | [port, T1, T8] | 788054ff2064ee661d104a8f | Apply the host type and equality laws and Expand control flow or make types explicit. ∅ → `) ; already_exists = here ; i += 1 ;` |
| `evidence.rs: EvidenceMap::add -102,0+136,11` | [port, T1] | 7478678bbe4096d0c84bf801 | Apply the host type and equality laws. ∅ → `let address = conflicting . va … ss ( ) . clone (` |
| `evidence.rs: EvidenceMap::add -128,3+173,0` | [port, T8] | 96dc2bfa52e0b2cbed7b83c5 | Expand control flow or make types explicit. `} else {` → ∅ |
| `evidence.rs: EvidenceMap::add -137,0+179,13` | [port, T6] | c67e33805bdd5bcf7c7f6111 | Find the same entry and update by index or reinsert. ∅ → `address , evidence ) ; } , None => { let address =` |
| `evidence.rs: EvidenceMap::add -146,4+201,23` | [port, T9] | d11720153b52e51b85765b6c | Write out defaults, copies or vector construction. `, vec ! [` → `; let mut evidence : Vec < Dou … vidence . push (` |
| `evidence.rs: EvidenceMap::add -155,1+229,11` | [port, T6, T9] | f0efb86a62b850a0ac29fcc2 | Find the same entry and update by index or reinsert and Write out defaults, copies or vector construction. `]` → `) ; self . map . insert ( address , evidence` |
| `evidence.rs: EvidenceMap::add -160,0+244,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `evidence.rs: EvidenceMap::is_empty -14,1+14,3` | [port, T5] | 9fcb2d91a10271cb2bd0af1b | Use the unique-key vector representation. `is_empty` → `entries . len` |
| `evidence.rs: EvidenceMap::is_empty -17,0+19,2` | [port, T9] | dd42e3cec86a3bbc5776064a | Write out defaults, copies or vector construction. ∅ → `== 0` |
| `evidence.rs: EvidenceMap::is_full -17,0+17,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `evidence.rs: EvidenceMap::is_full -23,2+24,2` | [port, T8] | ae0551f6c40f523fcd3baf31 | Expand control flow or make types explicit. `. is_some_and` → `{ Some` |
| `evidence.rs: EvidenceMap::is_full -26,1+27,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `evidence.rs: EvidenceMap::is_full -28,1+28,2` | [port, T8] | 6b410677de8b458cdbdbe5b5 | Expand control flow or make types explicit. `∣` → `) =>` |
| `evidence.rs: EvidenceMap::is_full -36,1+37,4` | [port, T8] | d9375f7206c0c0f469130d5f | Expand control flow or make types explicit. `)` → `, None => false` |
| `evidence.rs: EvidenceMap::is_full -38,0+42,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `evidence.rs: EvidenceMap::iter -1,38+1,0` | [port, T14] | ddbe148b7c54b5e94d124412 | See the omission and its reason above |
| `evidence.rs: EvidenceMap::len -14,0+14,2` | [port, T5] | e7341ed7072c1f3015f263c3 | Use the unique-key vector representation. ∅ → `entries .` |
| `evidence.rs: EvidenceMap::new -8,1+8,5` | [port, T5, T9] | af183ccc7584e5eeb7b9e02c | Use the unique-key vector representation and write out defaults, copies or vector construction. `Self` → `EvidenceMap { map : VecMap` |
| `evidence.rs: EvidenceMap::new -10,1+14,1` | [port, T5, T9] | b9987bae58713c72d16484b3 | Use the unique-key vector representation and write out defaults, copies or vector construction. `default` → `new` |
| `evidence.rs: EvidenceMap::new -14,0+18,1` | [port, T5, T9] | b186df39c72b7bb2cc2b333c | Use the unique-key vector representation and write out defaults, copies or vector construction. ∅ → `}` |
| `evidence.rs: EvidenceMap (borrowed)::into_iter -1,18+1,0` | [port, T14] | 65180e3911e145ff1c9adf7c | See the omission and its reason above |
| `evidence.rs: EvidenceMap (owned)::into_iter -1,18+1,0` | [port, T14] | 85a9daa230e31760f9dc44a1 | See the omission and its reason above |
| `evidence.rs: type IntoIter (borrowed) -1,25+1,0` | [port, T14] | b702f4fcfe0f800a566fa636 | See the omission and its reason above |
| `evidence.rs: type IntoIter (owned) -1,23+1,0` | [port, T14] | 25624fbc57b0e50842a0cc6a | See the omission and its reason above |
| `evidence.rs: type Item (borrowed) -1,18+1,0` | [port, T14] | 28001bac96617f1039ac98a6 | See the omission and its reason above |
| `evidence.rs: type Item (owned) -1,16+1,0` | [port, T14] | dea343602850953c805ab3f4 | See the omission and its reason above |
| `keeper.rs: compute_threshold -61,9+61,0` | [port, T8] | e76f91ca3ad507b55f2c871d | Expand control flow or make types explicit. `match value { NilOrVal :: Val ( value )` → ∅ |
| `keeper.rs: compute_threshold -80,0+71,10` | [port, T8] | 2cec7bfd40db562f6506b535 | Expand control flow or make types explicit. ∅ → `) { match value { NilOrVal :: Val ( value` |
| `keeper.rs: compute_threshold -96,11+97,0` | [port, T8] | 7c7907c8f8b256b59251ced3 | Expand control flow or make types explicit. `if thresholds . quorum . is_me … , total_weight )` → ∅ |
| `keeper.rs: compute_threshold -111,3+101,3` | [port, T8] | fc230cb0063c4e8437f6ff7b | Expand control flow or make types explicit. `, _ =>` → `} } else` |
| `keeper.rs: compute_threshold -151,1+141,0` | [port, T8] | daca8f1700f1b681dc2765b7 | Expand control flow or make types explicit. `}` → ∅ |
| `keeper.rs: filter_votes -1,0+1,124` | [port, T6] | 18df26c4c01a729db38450e9 | Find the same entry and update by index or reinsert. ∅ → `fn filter_votes < Ctx > ( vote … i += 1 ; } out }` |
| `keeper.rs: threshold_to_output -4,1+4,1` | [port, T1] | cbc58f458be9e56ce50915cc | Apply the host type and equality laws. `Value` → `Id` |
| `keeper.rs: threshold_to_output -15,1+15,1` | [port, T1] | cbc58f458be9e56ce50915cc | Apply the host type and equality laws. `Value` → `Id` |
| `keeper.rs: threshold_to_output -30,1+30,1` | [port, T1] | cbc58f458be9e56ce50915cc | Apply the host type and equality laws. `Value` → `Id` |
| `keeper.rs: Output::clone -1,0+1,88` | [port, T9] | 4a4c5bc6ee274777566d8c34 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  … ound ( * r ) } }` |
| `keeper.rs: Output::eq -1,0+1,130` | [port, T9] | 3868625b3086eac9a18692bd | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel … , _ => false } }` |
| `keeper.rs: PerRound::add -40,3+40,1` | [port, T6] | 00ef49b7ba8ec70631d65a30 | Find the same entry and update by index or reinsert. `received_votes . iter` → `find_vote` |
| `keeper.rs: PerRound::add -44,14+42,0` | [port, T6] | 510770469af19eec536f6910 | Find the same entry and update by index or reinsert. `) . position ( ∣ v ∣ { v . vote_type ( ) ==` → ∅ |
| `keeper.rs: PerRound::add -63,7+47,1` | [port, T6] | 5df0a9c0384170fe13b902a4 | Find the same entry and update by index or reinsert. `&& v . validator_address ( ) ==` → `,` |
| `keeper.rs: PerRound::add -75,1+53,0` | [port, T6] | c6206031bd083515d1c32d81 | Find the same entry and update by index or reinsert. `}` → ∅ |
| `keeper.rs: PerRound::add -88,0+65,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `keeper.rs: PerRound::add -98,1+76,3` | [port, T1] | c71e2bd2499081754f62739f | Apply the host type and equality laws. `!=` → `. eq (` |
| `keeper.rs: PerRound::add -103,0+83,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `keeper.rs: PerRound::add -171,1+152,3` | [port, T6] | a6f94873eb1cdce3e43b0ea3 | Find the same entry and update by index or reinsert. `[` → `. set (` |
| `keeper.rs: PerRound::add -173,2+156,1` | [port, T6] | 58b1b74a24659687fb0789e1 | Find the same entry and update by index or reinsert. `] =` → `,` |
| `keeper.rs: PerRound::add -176,0+158,1` | [port, T6] | ba383e5e8e94ad6de88837cb | Find the same entry and update by index or reinsert. ∅ → `)` |
| `keeper.rs: PerRound::add -236,1+219,3` | [port, T6] | a6f94873eb1cdce3e43b0ea3 | Find the same entry and update by index or reinsert. `[` → `. set (` |
| `keeper.rs: PerRound::add -238,2+223,1` | [port, T6] | 58b1b74a24659687fb0789e1 | Find the same entry and update by index or reinsert. `] =` → `,` |
| `keeper.rs: PerRound::add -241,0+225,1` | [port, T6] | ba383e5e8e94ad6de88837cb | Find the same entry and update by index or reinsert. ∅ → `)` |
| `keeper.rs: PerRound::add -259,0+244,2` | [port, T9] | b9c0a98a0dad452f81e92bc9 | Write out defaults, copies or vector construction. ∅ → `. message` |
| `keeper.rs: PerRound::addresses_weights -1,20+1,0` | [port, T14] | 9a0cee6573999f1baaa91096 | See the omission and its reason above |
| `keeper.rs: PerRound::emitted_outputs -1,24+1,0` | [port, T14] | 1b669de0465dd0898def5ab4 | See the omission and its reason above |
| `keeper.rs: PerRound::find_vote -1,0+1,87` | [port, T6] | 98d89c42cb257042489db18f | Find the same entry and update by index or reinsert. ∅ → `fn find_vote ( & self , vote_t …  += 1 ; } None }` |
| `keeper.rs: PerRound::get_vote -28,0+28,18` | [port, T6, T8] | 93aec332747cb8d50af83289 | Find the same entry and update by index or reinsert and Expand control flow or make types explicit. ∅ → `match self . find_vote ( vote_ …  i ) => Some ( &` |
| `keeper.rs: PerRound::get_vote -31,3+49,3` | [port, T6] | b6c65fe1059d5e03bdbe77e5 | Find the same entry and update by index or reinsert. `. iter (` → `[ i ]` |
| `keeper.rs: PerRound::get_vote -35,23+53,4` | [port, T6] | c8c915935e106c4087e33449 | Find the same entry and update by index or reinsert. `. find ( move ∣ vote ∣ vote .  … ( ) == address )` → `, None => None` |
| `keeper.rs: PerRound::get_vote -59,0+58,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `keeper.rs: PerRound::new -1,13+1,0` | [port, T14] | 92324a7aeffe2e54f6a54e90 | See the omission and its reason above |
| `keeper.rs: PerRound::precommits_for_value -24,0+24,3` | [port, T6] | 55e259ce997e600f39d021d9 | Find the same entry and update by index or reinsert. ∅ → `filter_votes ( &` |
| `keeper.rs: PerRound::precommits_for_value -27,17+30,1` | [port, T6] | 79ce1a0d5fe5dbb4aff96681 | Find the same entry and update by index or reinsert. `. iter ( ) . filter ( ∣ v ∣ { v . vote_type ( ) ==` → `,` |
| `keeper.rs: PerRound::precommits_for_value -47,7+34,1` | [port, T6] | af67b8b78777221c7be0a290 | Find the same entry and update by index or reinsert. `&& v . value ( ) ==` → `,` |
| `keeper.rs: PerRound::precommits_for_value -65,9+46,0` | [port, T9] | ff0e6200aa5a13735172f573 | Write out defaults, copies or vector construction. `} ) . cloned ( ) . collect (` → ∅ |
| `keeper.rs: PerRound::votes -1,18+1,0` | [port, T14] | 48f904f41d4578a614b93327 | See the omission and its reason above |
| `keeper.rs: PerRound::with_expected_number_of_votes -7,0+7,13` | [port, T8] | d68432a865d2b8020f40d277 | Expand control flow or make types explicit. ∅ → `, Tracked ( validator_set ) :  … : ValidatorSet >` |
| `keeper.rs: PerRound::with_expected_number_of_votes -11,1+24,4` | [port, T8, T9] | a30e9ed3183a1c3f11ac1281 | Expand control flow or make types explicit and write out defaults, copies or vector construction. `Self` → `let p = PerRound` |
| `keeper.rs: PerRound::with_expected_number_of_votes -13,0+29,16` | [port, T9] | 14dbef3e9f914981c05a3ed4 | Write out defaults, copies or vector construction. ∅ → `votes : RoundVotes :: new ( )  … hts :: new ( ) ,` |
| `keeper.rs: PerRound::with_expected_number_of_votes -22,2+54,3` | [port, T5, T9] | 29f0064b0cad6d350ed172cd | Use the unique-key vector representation and write out defaults, copies or vector construction. `.. Self` → `emitted_outputs : VecSet` |
| `keeper.rs: PerRound::with_expected_number_of_votes -25,1+58,1` | [port, T5, T9] | b9987bae58713c72d16484b3 | Use the unique-key vector representation and write out defaults, copies or vector construction. `default` → `new` |
| `keeper.rs: PerRound::with_expected_number_of_votes -28,0+61,4` | [port, T9] | 28ea0a29e17fd9ee7eb39107 | Write out defaults, copies or vector construction. ∅ → `, polka_certificate : None` |
| `keeper.rs: PerRound::with_expected_number_of_votes -29,0+66,2` | [port, T8] | de1ac38f7adaf24049046138 | Expand control flow or make types explicit. ∅ → `; p` |
| `keeper.rs: VoteKeeper::all_rounds -1,23+1,0` | [port, T14] | a4ed8e56d69e8f8084120a9e | See the omission and its reason above |
| `keeper.rs: VoteKeeper::apply_vote_inner -45,1+45,10` | [port, T6] | 685e2aa88aa6070c468523db | Find the same entry and update by index or reinsert. `per_round` → `vote_round = vote . round ( ) ; let entry` |
| `keeper.rs: VoteKeeper::apply_vote_inner -51,1+60,1` | [port, T6] | 474b93a94394d28e356ccfcf | Find the same entry and update by index or reinsert. `entry` → `remove` |
| `keeper.rs: VoteKeeper::apply_vote_inner -53,4+62,2` | [port, T6] | 7f396cc604d787382b8d624a | Find the same entry and update by index or reinsert. `vote . round (` → `& vote_round` |
| `keeper.rs: VoteKeeper::apply_vote_inner -58,4+65,4` | [port, T8] | e5408e63214009e39075091f | Expand control flow or make types explicit. `) . or_insert (` → `; let fresh =` |
| `keeper.rs: VoteKeeper::apply_vote_inner -75,0+82,7` | [port, T8] | c63bdaa9b05b5c56d0fe9142 | Expand control flow or make types explicit. ∅ → `, Tracked ( & self . validator_set` |
| `keeper.rs: VoteKeeper::apply_vote_inner -79,0+93,6` | [port, T8] | 846b7f87617f47be60aaf05d | Expand control flow or make types explicit. ∅ → `mut per_round = match entry {` |
| `keeper.rs: VoteKeeper::apply_vote_inner -81,1+101,1` | [port, T8] | 734d5a5378772d311afd3895 | Expand control flow or make types explicit. `validator` → `p` |
| `keeper.rs: VoteKeeper::apply_vote_inner -83,0+103,10` | [port, T8] | abd0464bbbaf8a9f094e967b | Expand control flow or make types explicit. ∅ → `=> p , None => fresh } ; let weight` |
| `keeper.rs: VoteKeeper::apply_vote_inner -84,0+114,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::apply_vote_inner -96,1+127,0` | [port, T8] | 1b61e5a19de123ee7fd9757b | Expand control flow or make types explicit. `else` → ∅ |
| `keeper.rs: VoteKeeper::apply_vote_inner -98,0+128,14` | [port, T6] | cb26505ce6f6b53792933561 | Find the same entry and update by index or reinsert. ∅ → `None => { self . per_round . i …  , per_round ) ;` |
| `keeper.rs: VoteKeeper::apply_vote_inner -102,4+146,6` | [port, T8] | 608cfba37e61cf459ec7626e | Expand control flow or make types explicit. `; let weight =` → `, Some ( validator ) =>` |
| `keeper.rs: VoteKeeper::apply_vote_inner -111,0+157,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `keeper.rs: VoteKeeper::apply_vote_inner -165,0+212,11` | [port, T6] | ebef9d1623706d41f44d107e | Find the same entry and update by index or reinsert. ∅ → `self . per_round . insert ( vote_round , per_round ) ;` |
| `keeper.rs: VoteKeeper::apply_vote_inner -182,0+240,1` | [port, T9] | 1385f732d8d3c48df8e868d9 | Write out defaults, copies or vector construction. ∅ → `&` |
| `keeper.rs: VoteKeeper::apply_vote_inner -245,0+304,3` | [port, T9] | 77c42efa529c16e851df728d | Write out defaults, copies or vector construction. ∅ → `filter_votes ( &` |
| `keeper.rs: VoteKeeper::apply_vote_inner -248,16+310,1` | [port, T9] | e2a51632c30991fd4acd1c2e | Write out defaults, copies or vector construction. `. iter ( ) . filter ( ∣ v ∣ v . vote_type ( ) ==` → `,` |
| `keeper.rs: VoteKeeper::apply_vote_inner -267,7+314,1` | [port, T9] | 8f82f8c9ddb364c3374ab666 | Write out defaults, copies or vector construction. `&& v . value ( ) ==` → `,` |
| `keeper.rs: VoteKeeper::apply_vote_inner -276,8+317,0` | [port, T9] | cafdc4898a0c1472721e5f7e | Write out defaults, copies or vector construction. `) . cloned ( ) . collect (` → ∅ |
| `keeper.rs: VoteKeeper::apply_vote_inner -299,0+332,4` | [port, T1] | 12c286c272d376ffbd9ee4c0 | Apply the host type and equality laws. ∅ → `( ) . clone` |
| `keeper.rs: VoteKeeper::apply_vote_inner -324,0+361,5` | [port, T1] | 1d757f395f434e672fa8d902 | Apply the host type and equality laws. ∅ → `round . lt ( &` |
| `keeper.rs: VoteKeeper::apply_vote_inner -329,2+371,1` | [port, T1] | c8cf3748954121a763b047e4 | Apply the host type and equality laws. `> round` → `)` |
| `keeper.rs: VoteKeeper::apply_vote_inner -381,0+422,11` | [port, T6] | ebef9d1623706d41f44d107e | Find the same entry and update by index or reinsert. ∅ → `self . per_round . insert ( vote_round , per_round ) ;` |
| `keeper.rs: VoteKeeper::apply_vote_inner -388,0+440,1` | [port, T8] | b3c73d7f383d1f9fad19063e | Expand control flow or make types explicit. ∅ → `=>` |
| `keeper.rs: VoteKeeper::apply_vote_inner -399,1+452,0` | [port, T8] | 4bb290830f263212a1f79eea | Expand control flow or make types explicit. `=>` → ∅ |
| `keeper.rs: VoteKeeper::apply_vote_inner -419,0+471,5` | [port, T8] | 9f13717bf4e0ee48c91a99c5 | Expand control flow or make types explicit. ∅ → `else { None } ,` |
| `keeper.rs: VoteKeeper::commit_certificate -29,0+29,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::commit_certificate -35,2+36,2` | [port, T8] | bb9a5782330d645944244564 | Expand control flow or make types explicit. `. filter` → `{ Some` |
| `keeper.rs: VoteKeeper::commit_certificate -38,1+39,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `keeper.rs: VoteKeeper::commit_certificate -40,2+40,3` | [port, T8] | 0d591c6e487a774e6ea7e8e5 | Expand control flow or make types explicit. `∣ &` → `) => if` |
| `keeper.rs: VoteKeeper::commit_certificate -45,1+46,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `keeper.rs: VoteKeeper::commit_certificate -48,0+51,5` | [port, T8] | deb177f01ad1bd2a160b2630 | Expand control flow or make types explicit. ∅ → `{ Some ( cert )` |
| `keeper.rs: VoteKeeper::commit_certificate -49,0+57,10` | [port, T8] | d739de73067353cbda9e3d0d | Expand control flow or make types explicit. ∅ → `else { None } , None => None } }` |
| `keeper.rs: VoteKeeper::conflicting_vote -26,1+26,1` | [port, T8] | 70ca84103146606fc3ef3406 | Expand control flow or make types explicit. `existing` → `per_round` |
| `keeper.rs: VoteKeeper::conflicting_vote -28,0+28,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::conflicting_vote -41,1+42,19` | [port, T8] | 3923172b5bf911ce3fe240d5 | Expand control flow or make types explicit. `?` → `{ Some ( p ) => p , None => re …  match per_round` |
| `keeper.rs: VoteKeeper::conflicting_vote -57,1+76,13` | [port, T8] | b5772dd1b6bf781148d05859 | Expand control flow or make types explicit. `?` → `{ Some ( e ) => e , None => return None }` |
| `keeper.rs: VoteKeeper::conflicting_vote -60,0+91,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `keeper.rs: VoteKeeper::conflicting_vote -65,1+97,3` | [port, T1] | c71e2bd2499081754f62739f | Apply the host type and equality laws. `!=` → `. eq (` |
| `keeper.rs: VoteKeeper::conflicting_vote -70,0+104,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `keeper.rs: VoteKeeper::detect_equivocation -41,0+41,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::detect_equivocation -48,1+49,7` | [port, T8] | 63c8d13cf24a5ad4578e5248 | Expand control flow or make types explicit. `?` → `{ Some ( e ) => e` |
| `keeper.rs: VoteKeeper::detect_equivocation -53,0+60,6` | [port, T8] | 7c43b111a47ec338c2f47cc9 | Expand control flow or make types explicit. ∅ → `, None => return None }` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -18,0+18,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -30,2+31,6` | [port, T8] | 7cc579cedd11ab9a8f655a86 | Expand control flow or make types explicit. `. is_some_and` → `{ None => false , Some` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -33,1+38,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -35,1+39,14` | [port, T8] | 75195d700dbd041f5afab7b9 | Expand control flow or make types explicit. `∣` → `) => { let mut i : usize = 0 ; while i <` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -38,1+55,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -41,4+58,2` | [port, T8] | 40da1e43677f2b28cd089319 | Expand control flow or make types explicit. `. any ( ∣` → `{ let` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -50,1+65,10` | [port, T1, T8] | 244494093f09e61a4ef696ec | Apply the host type and equality laws and Expand control flow or make types explicit. `∣` → `= & pairs [ i ] ; if matches_vote (` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -52,5+76,1` | [port, T1] | 0cfecf566062b29ce763ed26 | Apply the host type and equality laws. `== vote ∣∣ c ==` → `,` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -59,0+79,6` | [port, T1] | 4d801ae56a9506b8d1a4199e | Apply the host type and equality laws. ∅ → `∣∣ matches_vote ( c , vote` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -60,0+86,4` | [port, T8] | 7629f989fa601dd45839dce1 | Expand control flow or make types explicit. ∅ → `{ return true ;` |
| `keeper.rs: VoteKeeper::has_equivocation_evidence -61,0+91,9` | [port, T8] | 04297f1badee95fc8860c7f2 | Expand control flow or make types explicit. ∅ → `i += 1 ; } false } } }` |
| `keeper.rs: VoteKeeper::has_vote -18,0+18,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::has_vote -31,2+32,6` | [port, T8] | 22c3252894a9c414b4608eac | Expand control flow or make types explicit. `. and_then` → `{ None => false , Some` |
| `keeper.rs: VoteKeeper::has_vote -34,1+39,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `keeper.rs: VoteKeeper::has_vote -36,1+40,3` | [port, T8] | 8fcc211cbed579b03a8e2351 | Expand control flow or make types explicit. `∣` → `) => match` |
| `keeper.rs: VoteKeeper::has_vote -53,0+59,8` | [port, T8] | be5f31248d72c62df80a2b87 | Expand control flow or make types explicit. ∅ → `{ None => false , Some ( existing` |
| `keeper.rs: VoteKeeper::has_vote -54,7+68,1` | [port, T8] | 6d066c75eba403e0d47ce9b0 | Expand control flow or make types explicit. `. is_some_and ( ∣ existing ∣ {` → `=>` |
| `keeper.rs: VoteKeeper::has_vote -66,1+74,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `keeper.rs: VoteKeeper::has_vote -71,0+81,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `keeper.rs: VoteKeeper::has_vote -96,1+107,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `keeper.rs: VoteKeeper::has_vote -98,0+108,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -19,2+19,0` | [port, T8] | 634417eff26888a4d1859ea4 | Expand control flow or make types explicit. `Some (` → ∅ |
| `keeper.rs: VoteKeeper::is_saturated_conflict -22,1+20,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `keeper.rs: VoteKeeper::is_saturated_conflict -24,0+21,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -37,2+35,7` | [port, T8] | 07227608ab44baf7c798ead9 | Expand control flow or make types explicit. `. and_then` → `{ None => return false , Some` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -40,1+43,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `keeper.rs: VoteKeeper::is_saturated_conflict -42,1+44,3` | [port, T8] | 8fcc211cbed579b03a8e2351 | Expand control flow or make types explicit. `∣` → `) => match` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -59,2+63,0` | [port, T8] | f2eadc97273885028851b6bd | Expand control flow or make types explicit. `) else` → ∅ |
| `keeper.rs: VoteKeeper::is_saturated_conflict -62,0+64,2` | [port, T8] | 0fbc2b10e919efeebd802605 | Expand control flow or make types explicit. ∅ → `None =>` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -64,1+68,8` | [port, T8] | cb34766913aa65c81848ad18 | Expand control flow or make types explicit. `;` → `, Some ( existing ) => existing }` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -67,0+78,1` | [port, T1] | d0e2ce3e2b4d58ee1ec7e524 | Apply the host type and equality laws. ∅ → `!` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -72,1+84,3` | [port, T1] | c71e2bd2499081754f62739f | Apply the host type and equality laws. `!=` → `. eq (` |
| `keeper.rs: VoteKeeper::is_saturated_conflict -77,0+91,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `keeper.rs: VoteKeeper::is_threshold_met -29,0+29,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::is_threshold_met -37,2+38,2` | [port, T8] | ae0551f6c40f523fcd3baf31 | Expand control flow or make types explicit. `. is_some_and` → `{ Some` |
| `keeper.rs: VoteKeeper::is_threshold_met -40,1+41,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `keeper.rs: VoteKeeper::is_threshold_met -42,2+42,2` | [port, T8] | cddaea5dd511411176a2cd45 | Expand control flow or make types explicit. `∣ {` → `) =>` |
| `keeper.rs: VoteKeeper::is_threshold_met -66,0+66,4` | [port, T8] | 36ba5c20df68d43f4bf8c313 | Expand control flow or make types explicit. ∅ → `, None => false` |
| `keeper.rs: VoteKeeper::is_threshold_met -67,1+71,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `keeper.rs: VoteKeeper::max_round -1,32+1,0` | [port, T14] | a7d8b335d9033d6f4767ce79 | See the omission and its reason above |
| `keeper.rs: VoteKeeper::new -25,1+25,1` | [port, T5] | 180a1b0f3a07c49cb2e40bce | Use the unique-key vector representation. `BTreeMap` → `VecMap` |
| `keeper.rs: VoteKeeper::new -33,1+33,1` | [port, T5] | 180a1b0f3a07c49cb2e40bce | Use the unique-key vector representation. `BTreeMap` → `VecMap` |
| `keeper.rs: VoteKeeper::polka_certificate -29,0+29,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `keeper.rs: VoteKeeper::polka_certificate -38,2+39,6` | [port, T8] | 7786acc14e74dafbd8fdb569 | Expand control flow or make types explicit. `. and_then` → `{ None => None , Some` |
| `keeper.rs: VoteKeeper::polka_certificate -41,1+46,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `keeper.rs: VoteKeeper::polka_certificate -43,2+47,3` | [port, T8] | e21d1bc00d7e971404132757 | Expand control flow or make types explicit. `∣ {` → `) => match` |
| `keeper.rs: VoteKeeper::polka_certificate -52,2+57,2` | [port, T8] | bb9a5782330d645944244564 | Expand control flow or make types explicit. `. filter` → `{ Some` |
| `keeper.rs: VoteKeeper::polka_certificate -55,1+60,0` | [port, T8] | 296f62fe7cd84699271ff9c3 | Expand control flow or make types explicit. `∣` → ∅ |
| `keeper.rs: VoteKeeper::polka_certificate -57,2+61,3` | [port, T8] | 0d591c6e487a774e6ea7e8e5 | Expand control flow or make types explicit. `∣ &` → `) => if` |
| `keeper.rs: VoteKeeper::polka_certificate -62,1+67,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `keeper.rs: VoteKeeper::polka_certificate -65,1+72,4` | [port, T8] | 3e60e2009873d7e6724771aa | Expand control flow or make types explicit. `}` → `{ Some ( cert` |
| `keeper.rs: VoteKeeper::polka_certificate -68,0+78,11` | [port, T8] | fb3c83d3ca7370a2730952f2 | Expand control flow or make types explicit. ∅ → `else { None } , None => None } } }` |
| `keeper.rs: VoteKeeper::rounds -1,17+1,0` | [port, T14] | 90eb9ec6b2663a2585b728ca | See the omission and its reason above |
| `keeper.rs: VoteKeeper::take_evidence -14,5+14,1` | [port, T4] | 32f1724f056e312bdaa80794 | Leave the default behind during replacement. `core :: mem :: take` → `replace` |
| `keeper.rs: VoteKeeper::take_evidence -25,0+21,6` | [port, T4] | 10d664b8e02adbc1ca44af5e | Leave the default behind during replacement. ∅ → `, EvidenceMap :: new ( )` |
| `keeper.rs: VoteKeeper::validator_set -1,17+1,0` | [port, T14] | 4b13cc060b6f7129774b8ac0 | See the omission and its reason above |
| `round_votes.rs: RoundVotes::default -1,13+1,0` | [port, T14] | 1805301c62b03fa391b8bd07 | See the omission and its reason above |
| `round_weights.rs: RoundWeights::default -1,13+1,0` | [port, T14] | 1805301c62b03fa391b8bd07 | See the omission and its reason above |
| `round_weights.rs: RoundWeights::get -10,1+10,1` | [port, T1] | c33b306f9c9b34b56ca82fa4 | Apply the host type and equality laws. `Address` → `A` |
| `round_weights.rs: RoundWeights::get -14,5+14,0` | [port, T1] | 396c5f97ecb9ca507578f07e | Apply the host type and equality laws. `where Address : Ord ,` → ∅ |
| `round_weights.rs: RoundWeights::get -20,1+15,1` | [port, T8] | 91e48cb7c19b706492e2cb85 | Expand control flow or make types explicit. `*` → `match` |
| `round_weights.rs: RoundWeights::get -29,2+24,2` | [port, T8] | 3536416508a7920d4f656eeb | Expand control flow or make types explicit. `. unwrap_or` → `{ Some` |
| `round_weights.rs: RoundWeights::get -32,1+27,8` | [port, T8] | 0fdb8f654c2caaf1838f3a45 | Expand control flow or make types explicit. `&` → `w ) => * w , None =>` |
| `round_weights.rs: RoundWeights::get -34,1+36,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `round_weights.rs: RoundWeights::get -36,0+37,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `round_weights.rs: RoundWeights::get_inner -1,20+1,0` | [port, T14] | 47c314412c9df9af2fb73e7b | See the omission and its reason above |
| `round_weights.rs: RoundWeights::new -12,1+12,1` | [port, T5] | 180a1b0f3a07c49cb2e40bce | Use the unique-key vector representation. `BTreeMap` → `VecMap` |
| `round_weights.rs: RoundWeights::set_once -11,1+11,1` | [port, T1] | c33b306f9c9b34b56ca82fa4 | Apply the host type and equality laws. `Address` → `A` |
| `round_weights.rs: RoundWeights::set_once -17,7+17,0` | [port, T1] | 8465fcfe1fa8e301a64a8ec4 | Apply the host type and equality laws. `where Address : Clone + Ord ,` → ∅ |
| `round_weights.rs: RoundWeights::set_once -26,1+19,0` | [port, T5] | f65a2ea263cb7f61a4ae8e6d | Use the unique-key vector representation. `!` → ∅ |
| `round_weights.rs: RoundWeights::set_once -31,1+23,1` | [port, T5] | 21ec66249c28eb6eaebf3d50 | Use the unique-key vector representation. `contains_key` → `get` |
| `round_weights.rs: RoundWeights::set_once -34,0+26,4` | [port, T5] | d3d43db3ad247ed27185a18a | Use the unique-key vector representation. ∅ → `) . is_none (` |
| `round_weights.rs: RoundWeights::sum -10,0+10,4` | [port, T5] | cf9cdce95c28a8ff5ad06bc1 | Use the unique-key vector representation. ∅ → `let e = &` |
| `round_weights.rs: RoundWeights::sum -14,1+18,24` | [port, T5, T8] | 5c629301939cb8c97e1cefe3 | Use the unique-key vector representation and Expand control flow or make types explicit. `values` → `entries ; let mut weight : Vot … hile i < e . len` |
| `round_weights.rs: RoundWeights::sum -17,0+44,9` | [port, T8] | 5267dd6b5a91b261e0a11adf | Expand control flow or make types explicit. ∅ → `{ weight = weight + e [ i ]` |
| `round_weights.rs: RoundWeights::sum -18,3+54,6` | [port, T8] | 7140d308451811aa1271ad92 | Expand control flow or make types explicit. `sum ( )` → `1 ; i += 1 ;` |
| `round_weights.rs: RoundWeights::sum -22,0+61,2` | [port, T8] | 569d42f8e21d6c85b4ca813d | Expand control flow or make types explicit. ∅ → `weight }` |
| `value_weights.rs: ValuesWeights::add -10,1+10,1` | [port, T1] | a146af9546e1f486cc027569 | Apply the host type and equality laws. `Value` → `V` |
| `value_weights.rs: ValuesWeights::add -18,5+18,0` | [port, T1] | b54f44d6bc2740019097c00b | Apply the host type and equality laws. `where Value : Ord ,` → ∅ |
| `value_weights.rs: ValuesWeights::add -25,1+20,1` | [port, T6] | 431973168c53f8d644607d01 | Find the same entry and update by index or reinsert. `entry` → `old_weight` |
| `value_weights.rs: ValuesWeights::add -27,0+22,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `value_weights.rs: ValuesWeights::add -31,1+27,1` | [port, T6] | 2061d05d82b874b980e9af41 | Find the same entry and update by index or reinsert. `entry` → `get` |
| `value_weights.rs: ValuesWeights::add -33,0+29,1` | [port, T6] | 46d01052ad188159591546d3 | Find the same entry and update by index or reinsert. ∅ → `&` |
| `value_weights.rs: ValuesWeights::add -35,2+32,2` | [port, T8] | 70cd7b582d25e02e988ee71e | Expand control flow or make types explicit. `. or_insert` → `{ Some` |
| `value_weights.rs: ValuesWeights::add -38,0+35,8` | [port, T8] | 75a05f12bbb6f15739661bf3 | Expand control flow or make types explicit. ∅ → `w ) => * w , None =>` |
| `value_weights.rs: ValuesWeights::add -39,1+44,1` | [port, T8] | 79c0d8748507f0c833050c19 | Expand control flow or make types explicit. `)` → `}` |
| `value_weights.rs: ValuesWeights::add -41,1+46,1` | [port, T6] | 84d2126f57e8f110a2a716c6 | Find the same entry and update by index or reinsert. `*` → `let` |
| `value_weights.rs: ValuesWeights::add -44,1+49,1` | [port, T6] | 431973168c53f8d644607d01 | Find the same entry and update by index or reinsert. `entry` → `old_weight` |
| `value_weights.rs: ValuesWeights::add -51,1+56,1` | [port, T11] | 3e471277199b7642e287a392 | The precondition or invariant rules out this panic. `expect` → `unwrap` |
| `value_weights.rs: ValuesWeights::add -53,1+58,0` | [port, T11] | ea5aa1e6a5159846406e1d61 | The precondition or invariant rules out this panic. `"attempt to add with overflow"` → ∅ |
| `value_weights.rs: ValuesWeights::add -56,1+60,11` | [port, T6] | 3658d98584df3b15e1482b8b | Find the same entry and update by index or reinsert. `*` → `self . value_weights . insert ( value , entry ) ;` |
| `value_weights.rs: ValuesWeights::default -1,13+1,0` | [port, T14] | 1805301c62b03fa391b8bd07 | See the omission and its reason above |
| `value_weights.rs: ValuesWeights::get -10,1+10,1` | [port, T1] | a146af9546e1f486cc027569 | Apply the host type and equality laws. `Value` → `V` |
| `value_weights.rs: ValuesWeights::get -14,5+14,0` | [port, T1] | b54f44d6bc2740019097c00b | Apply the host type and equality laws. `where Value : Ord ,` → ∅ |
| `value_weights.rs: ValuesWeights::get -20,0+15,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `value_weights.rs: ValuesWeights::get -28,2+24,2` | [port, T8] | c3db5454f3e13753b9b78369 | Expand control flow or make types explicit. `. copied` → `{ Some` |
| `value_weights.rs: ValuesWeights::get -31,0+27,1` | [port, T8] | 0716b93662fa0509982d053b | Expand control flow or make types explicit. ∅ → `w` |
| `value_weights.rs: ValuesWeights::get -32,3+29,6` | [port, T8] | b8d8bdbfd54320691b792bfb | Expand control flow or make types explicit. `. unwrap_or (` → `=> * w , None =>` |
| `value_weights.rs: ValuesWeights::get -36,1+36,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `value_weights.rs: ValuesWeights::get -38,0+37,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `value_weights.rs: ValuesWeights::new -6,4+6,1` | [port, T5] | c8666e6b8eac1e29f2231826 | Use the unique-key vector representation. `ValuesWeights < Value >` → `Self` |
| `value_weights.rs: ValuesWeights::new -15,1+12,1` | [port, T5] | 180a1b0f3a07c49cb2e40bce | Use the unique-key vector representation. `BTreeMap` → `VecMap` |
| `value_weights.rs: ValuesWeights::sub -11,1+11,1` | [port, T1] | a146af9546e1f486cc027569 | Apply the host type and equality laws. `Value` → `V` |
| `value_weights.rs: ValuesWeights::sub -19,5+19,0` | [port, T1] | b54f44d6bc2740019097c00b | Apply the host type and equality laws. `where Value : Ord ,` → ∅ |
| `value_weights.rs: ValuesWeights::sub -26,2+21,0` | [port, T8] | 634417eff26888a4d1859ea4 | Expand control flow or make types explicit. `Some (` → ∅ |
| `value_weights.rs: ValuesWeights::sub -29,1+22,0` | [port, T8] | a70a0d6bb7759272cb246569 | Expand control flow or make types explicit. `)` → ∅ |
| `value_weights.rs: ValuesWeights::sub -31,0+23,1` | [port, T8] | 5832129a756510e102aba6b9 | Expand control flow or make types explicit. ∅ → `match` |
| `value_weights.rs: ValuesWeights::sub -35,1+28,1` | [port, T6] | 07053daddc64538fd96796d6 | Find the same entry and update by index or reinsert. `get_mut` → `get` |
| `value_weights.rs: ValuesWeights::sub -39,1+32,0` | [port, T8] | 1b61e5a19de123ee7fd9757b | Expand control flow or make types explicit. `else` → ∅ |
| `value_weights.rs: ValuesWeights::sub -41,8+33,2` | [port, T7] | 6ca3ea76c7afd2468b306c4f | Omit debug-only work. `debug_assert ! ( false , "sub  … lied weight" ) ;` → `None =>` |
| `value_weights.rs: ValuesWeights::sub -51,1+37,8` | [port, T8] | 6bfd0fbe01ae779bb13087af | Expand control flow or make types explicit. `;` → `, Some ( e ) => * e` |
| `value_weights.rs: ValuesWeights::sub -54,2+47,2` | [port, T6] | 0a4ae0cafb5c02bcf9106f03 | Find the same entry and update by index or reinsert. `* entry` → `let remaining` |
| `value_weights.rs: ValuesWeights::sub -64,1+57,1` | [port, T11] | 3e471277199b7642e287a392 | The precondition or invariant rules out this panic. `expect` → `unwrap` |
| `value_weights.rs: ValuesWeights::sub -66,1+59,0` | [port, T11] | 006187a00c834b0dfe3e7369 | The precondition or invariant rules out this panic. `"attempt to subtract with overflow"` → ∅ |
| `value_weights.rs: ValuesWeights::sub -68,6+60,0` | [port, T6] | e1af061043121f13812f16ad | Find the same entry and update by index or reinsert. `; let remaining = * entry` → ∅ |
| `value_weights.rs: ValuesWeights::sub -90,0+76,18` | [port, T6] | d6db3173c65da3b601234d20 | Find the same entry and update by index or reinsert. ∅ → `else { self . value_weights .  …  remaining ) ; }` |
| `value_weights.rs: ValuesWeights::sum -11,0+11,10` | [port, T5] | ae3bf81cd58383021980f9b3 | Use the unique-key vector representation. ∅ → `e = & self . value_weights . entries ; let` |
| `value_weights.rs: ValuesWeights::sum -18,4+28,12` | [port, T8] | 24e4489d0b2f9b12e46f3609 | Expand control flow or make types explicit. `for w in self` → `let mut i : usize = 0 ; while i < e` |
| `value_weights.rs: ValuesWeights::sum -23,3+41,1` | [port, T5, T8] | d15c18fb845f261f0561e924 | Use the unique-key vector representation and Expand control flow or make types explicit. `value_weights . values` → `len` |
| `value_weights.rs: ValuesWeights::sum -35,2+51,6` | [port, T5] | fd75ecd958e703bbd53665df | Use the unique-key vector representation. `* w` → `e [ i ] . 1` |
| `value_weights.rs: ValuesWeights::sum -39,1+59,1` | [port, T11] | 3e471277199b7642e287a392 | The precondition or invariant rules out this panic. `expect` → `unwrap` |
| `value_weights.rs: ValuesWeights::sum -41,1+61,0` | [port, T11] | 61c55870b1d87319c501b2f9 | The precondition or invariant rules out this panic. `"attempt to sum with overflow"` → ∅ |
| `value_weights.rs: ValuesWeights::sum -43,0+62,4` | [port, T8] | be53362024e971ae8b0523ad | Expand control flow or make types explicit. ∅ → `; i += 1` |
| `state.rs: RoundValue::clone -1,0+1,28` | [port, T9] | 0488672b8b260b162ac3bac0 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  … self . round } }` |
| `state.rs: RoundValue::eq -1,0+1,34` | [port, T9] | fa7147e454641494c08171fc | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel …  other . round }` |
| `state.rs: RoundValue::new -6,1+6,1` | [port, T1] | a146af9546e1f486cc027569 | Apply the host type and equality laws. `Value` → `V` |
| `state.rs: ScheduledTimeouts::check -45,0+45,4` | [port, T8] | 4d259fab81553466b667adc3 | Expand control flow or make types explicit. ∅ → `= self . bits` |
| `state.rs: ScheduledTimeouts::check -46,1+50,0` | [port, T8] | 093c8567f41cc27ffb283d64 | Expand control flow or make types explicit. `=` → ∅ |
| `state.rs: ScheduledTimeouts::check -54,8+57,0` | [port, T7] | 42c4d36f5b0b0eb5b5bd3a5c | Omit debug-only work. `debug_assert ! ( false , "Only … {timeout:?}" ) ;` → ∅ |
| `state.rs: ScheduledTimeouts::default -1,0+1,14` | [port, T9] | 1a4da8af60cfa1afe6e8e6ae | Write out defaults, copies or vector construction. ∅ → `fn default ( ) -> Self { Sched … s { bits : 0 } }` |
| `state.rs: State::add_trace -1,35+1,0` | [port, T14] | fde5479bdc546daea71e2ee0 | See the omission and its reason above |
| `state.rs: State::clone -1,0+1,70` | [port, T9] | c7b9bf31e2cdf128169f1628 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  … led_timeouts } }` |
| `state.rs: State::default -12,0+12,1` | [port, T1] | fa20d68d103e60584643578a | Apply the host type and equality laws. ∅ → `<` |
| `state.rs: State::default -15,0+16,3` | [port, T1] | 8b76a47649016c3b3b52025e | Apply the host type and equality laws. ∅ → `as Height >` |
| `state.rs: State::default -16,1+20,3` | [port, T1] | 403ea7ae30531e0d431603fd | Apply the host type and equality laws. `ZERO` → `zero ( )` |
| `state.rs: State::get_traces -1,20+1,0` | [port, T14] | 16630796d47e42437421140f | See the omission and its reason above |
| `state.rs: State::new -48,12+48,0` | [port, T7] | c5227ea2d424971817fd8a48 | Omit debug-only work. `, traces : alloc :: vec :: Vec :: default ( )` → ∅ |
| `state.rs: State::with_round -4,1+4,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state.rs: State::with_round -14,0+13,4` | [port, T8] | 04440235d0c863411e0d7ec2 | Expand control flow or make types explicit. ∅ → `let mut s =` |
| `state.rs: State::with_round -15,0+18,2` | [port, T8] | 3aeda56e58b9c0999224b498 | Expand control flow or make types explicit. ∅ → `; s` |
| `state.rs: State::with_round -21,1+26,1` | [port, T8] | 035b2637d5dd24f1ba37432e | Expand control flow or make types explicit. `self` → `s` |
| `state.rs: struct State -60,14+60,0` | [port, T7] | 4897c6dec689dc6ef25da8b2 | Omit debug-only work. `, traces : alloc :: vec :: Vec < Trace < Ctx > >` → ∅ |
| `state_machine.rs: apply -12,1+12,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: apply -41,0+40,6` | [port, T8] | cff696a8da2cb000ebd8c77e | Expand control flow or make types explicit. ∅ → `let mut state = state ;` |
| `state_machine.rs: apply -88,10+93,0` | [port, T7] | 09bb6f9934f014bca6d398ee | Omit debug-only work. `debug_trace ! ( state , Line :: L11Proposer ) ;` → ∅ |
| `state_machine.rs: apply -130,10+125,0` | [port, T7] | 542a7f505fd973eefd5fad67 | Omit debug-only work. `debug_trace ! ( state , Line :: L11NonProposer ) ;` → ∅ |
| `state_machine.rs: apply -160,11+145,0` | [port, T7] | 86d981772eee280541c9a8bf | Omit debug-only work. `{ debug_assert ! ( info . is_proposer ( ) ) ;` → ∅ |
| `state_machine.rs: apply -183,1+157,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -209,11+183,0` | [port, T7] | 9a9c66b66da73fe15dfe6bee | Omit debug-only work. `{ debug_trace ! ( state , Line :: L22 ) ;` → ∅ |
| `state_machine.rs: apply -233,1+196,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -284,11+247,0` | [port, T7] | 28562185142e80803b2a0e6c | Omit debug-only work. `{ debug_trace ! ( state , Line :: L28ValidProposal ) ;` → ∅ |
| `state_machine.rs: apply -308,1+260,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -336,21+288,0` | [port, T7] | c02930b15484062dc7d82f5e | Omit debug-only work. `{ debug_trace ! ( state , Line … InvalidValue ) ;` → ∅ |
| `state_machine.rs: apply -367,1+298,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -386,11+317,0` | [port, T7] | 796a82a38b2ef758ef6442db | Omit debug-only work. `{ debug_trace ! ( state , Line :: L59Proposer ) ;` → ∅ |
| `state_machine.rs: apply -407,1+327,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -420,11+340,0` | [port, T7] | 0c28c27c3b5abba52d060545 | Omit debug-only work. `{ debug_trace ! ( state , Line :: L59NonProposer ) ;` → ∅ |
| `state_machine.rs: apply -441,1+350,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -454,21+363,0` | [port, T7] | 38cf41ddb5f6a5eccf40d4b8 | Omit debug-only work. `{ debug_trace ! ( state , Line …  Line :: L35 ) ;` → ∅ |
| `state_machine.rs: apply -479,1+367,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -492,11+380,0` | [port, T7] | 73cf3f4b1f6944aa68d08d80 | Omit debug-only work. `{ debug_trace ! ( state , Line :: L45 ) ;` → ∅ |
| `state_machine.rs: apply -513,1+390,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -529,11+406,0` | [port, T7] | b416758743ec3f205c3f41ad | Omit debug-only work. `{ debug_trace ! ( state , Line :: L36ValidProposal ) ;` → ∅ |
| `state_machine.rs: apply -552,1+418,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -565,11+431,0` | [port, T7] | ba65482ab12cf04f7f743450 | Omit debug-only work. `{ debug_trace ! ( state , Line :: L61 ) ;` → ∅ |
| `state_machine.rs: apply -586,1+441,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -602,11+457,0` | [port, T7] | b416758743ec3f205c3f41ad | Omit debug-only work. `{ debug_trace ! ( state , Line :: L36ValidProposal ) ;` → ∅ |
| `state_machine.rs: apply -620,1+464,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -646,11+490,0` | [port, T7] | 19c7306d5a29273cf9ba2d51 | Omit debug-only work. `{ debug_trace ! ( state , Line :: L48 ) ;` → ∅ |
| `state_machine.rs: apply -661,1+494,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -672,11+505,0` | [port, T7] | 54e9719348ba25f10e9e9e17 | Omit debug-only work. `{ debug_trace ! ( state , Line :: L67 ) ;` → ∅ |
| `state_machine.rs: apply -695,1+517,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -710,1+532,4` | [port, T1] | 30b5e15dddb4299691582739 | Apply the host type and equality laws. `<` → `. lt ( &` |
| `state_machine.rs: apply -712,0+537,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `state_machine.rs: apply -713,11+539,0` | [port, T7] | 03fb7a6470ff7416c7b01662 | Omit debug-only work. `{ debug_trace ! ( state , Line :: L55 ) ;` → ∅ |
| `state_machine.rs: apply -730,1+545,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: apply -749,10+564,0` | [port, T7] | bfc15f656bca762e99891aca | Omit debug-only work. `; debug_trace ! ( state , Line :: L49 )` → ∅ |
| `state_machine.rs: commit -49,1+49,4` | [port, T1] | b93c97a48469ab3ebe13d908 | Apply the host type and equality laws. `==` → `. eq ( &` |
| `state_machine.rs: commit -58,0+61,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `state_machine.rs: is_valid_pol_round -29,1+29,4` | [port, T1] | 30b5e15dddb4299691582739 | Apply the host type and equality laws. `<` → `. lt ( &` |
| `state_machine.rs: is_valid_pol_round -33,0+36,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `state_machine.rs: precommit -78,0+78,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: precommit_nil -39,2+39,0` | [port, T2] | bd5ffaedcc62dfd4586a54c1 | Use the corresponding record field or constructor. `ctx .` → ∅ |
| `state_machine.rs: precommit_nil -43,0+41,2` | [port, T2] | 8ea7a3c8bb593eef0ebbfefc | Use the corresponding record field or constructor. ∅ → `ctx ,` |
| `state_machine.rs: precommit_nil -46,0+46,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: prevote -12,1+12,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: prevote -50,10+49,0` | [port, T11] | 89ba8ae0497bf2ed43bc8900 | The precondition or invariant rules out this panic. `assert_eq ! ( vr , Round :: Nil ) ;` → ∅ |
| `state_machine.rs: prevote -94,1+83,4` | [port, T1] | b93c97a48469ab3ebe13d908 | Apply the host type and equality laws. `==` → `. eq ( &` |
| `state_machine.rs: prevote -96,0+88,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `state_machine.rs: prevote -97,11+90,0` | [port, T7] | 2bd6a2b8771169fa789bd953 | Omit debug-only work. `{ debug_trace ! ( state , Line … dLockedValue ) ;` → ∅ |
| `state_machine.rs: prevote -114,1+96,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: prevote -120,11+102,0` | [port, T7] | cdd9a256ab1d32c674f9e569 | Omit debug-only work. `{ debug_trace ! ( state , Line … dLockedValue ) ;` → ∅ |
| `state_machine.rs: prevote -134,1+105,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: prevote -137,11+108,0` | [port, T7] | e9ead01aee641e42327cf95e | Omit debug-only work. `{ debug_trace ! ( state , Line … oLockedRound ) ;` → ∅ |
| `state_machine.rs: prevote -154,1+114,0` | [port, T7] | 6cff3944a65d767e3682cc8d | Omit debug-only work. `}` → ∅ |
| `state_machine.rs: prevote -169,0+128,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: prevote_nil -39,2+39,0` | [port, T2] | bd5ffaedcc62dfd4586a54c1 | Use the corresponding record field or constructor. `ctx .` → ∅ |
| `state_machine.rs: prevote_nil -43,0+41,2` | [port, T2] | 8ea7a3c8bb593eef0ebbfefc | Use the corresponding record field or constructor. ∅ → `ctx ,` |
| `state_machine.rs: prevote_nil -46,0+46,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: prevote_previous -12,1+12,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: prevote_previous -50,25+49,0` | [port, T11] | 98d3b40894af8af530cb1266 | The precondition or invariant rules out this panic. `assert ! ( vr >= Round :: Some …  . round ( ) ) ;` → ∅ |
| `state_machine.rs: prevote_previous -105,1+79,4` | [port, T1] | c66db82a81d779795b6e8230 | Apply the host type and equality laws. `<=` → `. le ( &` |
| `state_machine.rs: prevote_previous -107,0+84,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `state_machine.rs: prevote_previous -108,11+86,0` | [port, T7] | a12f81385e30406fcc667321 | Omit debug-only work. `{ debug_trace ! ( state , Line … dLockedRound ) ;` → ∅ |
| `state_machine.rs: prevote_previous -125,1+92,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: prevote_previous -138,1+105,4` | [port, T1] | b93c97a48469ab3ebe13d908 | Apply the host type and equality laws. `==` → `. eq ( &` |
| `state_machine.rs: prevote_previous -140,0+110,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `state_machine.rs: prevote_previous -141,11+112,0` | [port, T7] | 9e2b2b5e913f2e9142bd9cb4 | Omit debug-only work. `{ debug_trace ! ( state , Line … dLockedValue ) ;` → ∅ |
| `state_machine.rs: prevote_previous -158,1+118,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: prevote_previous -164,11+124,0` | [port, T7] | 73a22b107df7f9e7d595a59f | Omit debug-only work. `{ debug_trace ! ( state , Line :: L32InvalidValue ) ;` → ∅ |
| `state_machine.rs: prevote_previous -178,1+127,1` | [port, T7] | 3f8bc198dcf35d01352a9559 | Omit debug-only work. `}` → `,` |
| `state_machine.rs: prevote_previous -181,11+130,0` | [port, T7] | f8d1bafc727fa0868adcdcea | Omit debug-only work. `{ debug_trace ! ( state , Line … oLockedRound ) ;` → ∅ |
| `state_machine.rs: prevote_previous -198,1+136,0` | [port, T7] | 6cff3944a65d767e3682cc8d | Omit debug-only work. `}` → ∅ |
| `state_machine.rs: prevote_previous -208,2+145,0` | [port, T2] | bd5ffaedcc62dfd4586a54c1 | Use the corresponding record field or constructor. `ctx .` → ∅ |
| `state_machine.rs: prevote_previous -212,0+147,2` | [port, T2] | 8ea7a3c8bb593eef0ebbfefc | Use the corresponding record field or constructor. ∅ → `ctx ,` |
| `state_machine.rs: prevote_previous -215,0+152,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: propose -12,1+12,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: propose -51,0+50,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: propose -67,10+70,0` | [port, T7] | 08e5cac8ecb80ebc6c92bcce | Omit debug-only work. `) ; debug_trace ! ( state , Line :: L19` → ∅ |
| `state_machine.rs: propose_valid_or_get_value -12,1+12,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: propose_valid_or_get_value -33,3+32,2` | [port, T7, T8] | 6d9a8d9ab4818ac0633e6339 | Omit debug-only work and Expand control flow or make types explicit. `debug_trace ! (` → `let mut` |
| `state_machine.rs: propose_valid_or_get_value -37,5+35,2` | [port, T7, T8] | b529958885ecd33c6197f8dd | Omit debug-only work and Expand control flow or make types explicit. `, Line :: L14 )` → `= state` |
| `state_machine.rs: propose_valid_or_get_value -74,0+69,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: propose_valid_or_get_value -94,20+93,0` | [port, T7] | 627b47065c6aa0eafb916c21 | Omit debug-only work. `) ; debug_trace ! ( state , Li … te , Line :: L19` → ∅ |
| `state_machine.rs: propose_valid_or_get_value -148,0+127,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `state_machine.rs: propose_valid_or_get_value -156,10+139,0` | [port, T7] | eeff9fe89656c1c989d06300 | Omit debug-only work. `) ; debug_trace ! ( state , Line :: L18` → ∅ |
| `state_machine.rs: propose_valid_or_get_value -178,6+151,0` | [port, T7] | 3dbdd109ffeed699e8f09fb8 | Omit debug-only work. `) ; debug_assert ! ( newly_scheduled` → ∅ |
| `state_machine.rs: schedule_timeout_precommit -7,1+7,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: schedule_timeout_precommit -21,0+20,6` | [port, T8] | cff696a8da2cb000ebd8c77e | Expand control flow or make types explicit. ∅ → `let mut state = state ;` |
| `state_machine.rs: schedule_timeout_prevote -7,1+7,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: schedule_timeout_prevote -21,0+20,6` | [port, T8] | cff696a8da2cb000ebd8c77e | Expand control flow or make types explicit. ∅ → `let mut state = state ;` |
| `state_machine.rs: schedule_timeout_propose -7,1+7,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `state_machine.rs: schedule_timeout_propose -21,3+20,2` | [port, T7, T8] | 6d9a8d9ab4818ac0633e6339 | Omit debug-only work and Expand control flow or make types explicit. `debug_trace ! (` → `let mut` |
| `state_machine.rs: schedule_timeout_propose -25,5+23,2` | [port, T7, T8] | 31c378d7b304779e1b4fbf07 | Omit debug-only work and Expand control flow or make types explicit. `, Line :: L21ProposeTimeoutScheduled )` → `= state` |
| `state_machine.rs: schedule_timeout_propose -41,6+36,0` | [port, T7] | 3dbdd109ffeed699e8f09fb8 | Omit debug-only work. `) ; debug_assert ! ( newly_scheduled` → ∅ |
| `state_machine.rs: Info::is_proposer -13,1+13,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `state_machine.rs: Info::is_proposer -17,0+19,1` | [port, T1] | 0051eda29d67c32405cf15ce | Apply the host type and equality laws. ∅ → `)` |
| `sm/output.rs: Output::precommit -42,2+42,0` | [port, T2] | bd5ffaedcc62dfd4586a54c1 | Use the corresponding record field or constructor. `ctx .` → ∅ |
| `sm/output.rs: Output::precommit -46,0+44,2` | [port, T2] | 8ea7a3c8bb593eef0ebbfefc | Use the corresponding record field or constructor. ∅ → `ctx ,` |
| `sm/output.rs: Output::prevote -42,2+42,0` | [port, T2] | bd5ffaedcc62dfd4586a54c1 | Use the corresponding record field or constructor. `ctx .` → ∅ |
| `sm/output.rs: Output::prevote -46,0+44,2` | [port, T2] | 8ea7a3c8bb593eef0ebbfefc | Use the corresponding record field or constructor. ∅ → `ctx ,` |
| `sm/output.rs: Output::proposal -42,2+42,0` | [port, T2] | bd5ffaedcc62dfd4586a54c1 | Use the corresponding record field or constructor. `ctx .` → ∅ |
| `sm/output.rs: Output::proposal -46,0+44,2` | [port, T2] | 8ea7a3c8bb593eef0ebbfefc | Use the corresponding record field or constructor. ∅ → `ctx ,` |
| `transition.rs: Transition::with_output -4,1+4,0` | [port, T8] | 60a2c977d6c816a97fd635d6 | Expand control flow or make types explicit. `mut` → ∅ |
| `transition.rs: Transition::with_output -17,2+16,2` | [port, T8] | f80c48a98df88bec607d4abb | Expand control flow or make types explicit. `self .` → `Self {` |
| `transition.rs: Transition::with_output -20,1+19,1` | [port, T8] | b17f791b3d95eba7d09b36be | Expand control flow or make types explicit. `=` → `:` |
| `transition.rs: Transition::with_output -25,1+24,2` | [port, T8] | ebdec39ef0fd2993cdcaccaf | Expand control flow or make types explicit. `;` → `, ..` |
| `transition.rs: Transition::with_output -28,0+28,1` | [port, T8] | f531b64cec8974fa8001831b | Expand control flow or make types explicit. ∅ → `}` |
| `types.rs: clone_vec -1,0+1,75` | [port, T9] | 57362b2de9211b6a64032a8b | Write out defaults, copies or vector construction. ∅ → `fn clone_vec < T : Leaf > ( v  … i += 1 ; } out }` |
| `types.rs: new_precommit -1,0+1,66` | [port, T2] | b6cd6bd6d560d972ee6865fc | Use the corresponding record field or constructor. ∅ → `fn new_precommit < Ctx > ( ctx … nsion : None } }` |
| `types.rs: new_prevote -1,0+1,66` | [port, T2] | f7f12838b3d619df53a89019 | Use the corresponding record field or constructor. ∅ → `fn new_prevote < Ctx > ( ctx : … nsion : None } }` |
| `types.rs: new_proposal -1,0+1,58` | [port, T2] | ce332bdecea0b9a7fc5fff5b | Use the corresponding record field or constructor. ∅ → `fn new_proposal < Ctx > ( ctx  … ss : address } }` |
| `types.rs: replace -1,0+1,40` | [port, T4] | 002919ae6788269c21cc18d0 | Leave the default behind during replacement. ∅ → `fn replace < T > ( dst : & mut …  & mut x ) ; x }` |
| `types.rs: CommitCertificate::new -1,140+1,0` | [port, T14] | 06fe2ae4f938c6c9724c158b | See the omission and its reason above |
| `types.rs: CommitCertificate::votes -1,94+1,0` | [port, T14] | 9e8413d18ae0730019ce1a2c | See the omission and its reason above |
| `types.rs: CommitSignature::new -12,0+12,2` | [port, T1] | 123f2e2588be6a0041cb5b4d | Apply the host type and equality laws. ∅ → `Ctx ::` |
| `types.rs: CommitSignature::new -13,3+15,0` | [port, T1] | 66b7d552980286b9c8ab0e3a | Apply the host type and equality laws. `< Ctx >` → ∅ |
| `types.rs: Context::new_precommit -1,37+1,0` | [port, T14] | adff4fa890d07864ecda9396 | See the omission and its reason above |
| `types.rs: Context::new_prevote -1,37+1,0` | [port, T14] | 488d8e55a0bab3b1d0c33d3b | See the omission and its reason above |
| `types.rs: Context::new_proposal -1,37+1,0` | [port, T14] | 4c1a0d1e32bf6e264186b852 | See the omission and its reason above |
| `types.rs: Context::select_proposer -1,29+1,0` | [port, T14] | 9f249a8ac73cc754dfc9fe40 | See the omission and its reason above |
| `types.rs: EnterRoundCertificate::from_commit_certificate -24,1+24,10` | [port, T9] | 9ccac3c83fefefbbbcc294c8 | Write out defaults, copies or vector construction. `round_signatures` → `mut sigs : Vec < RoundSignature < Ctx > >` |
| `types.rs: EnterRoundCertificate::from_commit_certificate -26,0+35,17` | [port, T8, T9] | fb03cf54e2df215db3c72a03 | Expand control flow or make types explicit and write out defaults, copies or vector construction. ∅ → `Vec :: new ( ) ; let mut i : usize = 0 ; while i <` |
| `types.rs: EnterRoundCertificate::from_commit_certificate -30,1+56,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `types.rs: EnterRoundCertificate::from_commit_certificate -33,0+59,6` | [port, T8] | 2e69703cc24448bbf122c956 | Expand control flow or make types explicit. ∅ → `{ let cs = & certificate` |
| `types.rs: EnterRoundCertificate::from_commit_certificate -34,1+66,8` | [port, T8] | e7a9d9509f21b7d5c7fd7634 | Expand control flow or make types explicit. `map` → `commit_signatures [ i ] ; sigs . push` |
| `types.rs: EnterRoundCertificate::from_commit_certificate -36,4+75,0` | [port, T8] | 357bef4d25dff01ba69a157a | Expand control flow or make types explicit. `∣ cs ∣ {` → ∅ |
| `types.rs: EnterRoundCertificate::from_commit_certificate -77,5+112,0` | [port, T8] | 395fc08527996a3afbaea526 | Expand control flow or make types explicit. `} ) . collect (` → ∅ |
| `types.rs: EnterRoundCertificate::from_commit_certificate -84,0+114,5` | [port, T8] | d0827c1bf0082f97259c8ebe | Expand control flow or make types explicit. ∅ → `i += 1 ; }` |
| `types.rs: EnterRoundCertificate::from_commit_certificate -95,0+130,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `types.rs: EnterRoundCertificate::from_commit_certificate -105,0+144,2` | [port, T9] | fa17209527c8017f29ed1826 | Write out defaults, copies or vector construction. ∅ → `: sigs` |
| `types.rs: ExtendedCommitCertificate::from_commit_certificate_and_extensions -1,139+1,0` | [port, T14] | b797c6e769ec4bcd612f7964 | See the omission and its reason above |
| `types.rs: ExtendedCommitCertificate::from_votes -1,174+1,0` | [port, T14] | 482d24f697eed4e1844190ae | See the omission and its reason above |
| `types.rs: ExtendedCommitCertificate::sort_signatures_by_address -1,38+1,0` | [port, T14] | b8c1f8ce43d53a67c63b2c94 | See the omission and its reason above |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -13,3+13,3` | [port, T9] | 39b147d00918f3d4b494cc0e | Write out defaults, copies or vector construction. `CommitCertificate { height` → `let mut sigs` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -17,17+17,11` | [port, T9] | 82e296029dd8da049c689bc3 | Write out defaults, copies or vector construction. `self . height , round : self . … value_id . clone` → `Vec < CommitSignature < Ctx > > = Vec :: new` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -36,2+30,4` | [port, T9] | db26ce51e9f1d8461b7d909b | Write out defaults, copies or vector construction. `, commit_signatures` → `; let mut i` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -39,0+35,7` | [port, T8] | 9cd9bae0e228a8f9f2cd140c | Expand control flow or make types explicit. ∅ → `usize = 0 ; while i <` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -43,1+46,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -46,0+49,6` | [port, T8] | 7f9144323734dbfba9da2da5 | Expand control flow or make types explicit. ∅ → `{ let s = & self` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -47,1+56,8` | [port, T8] | e7a9d9509f21b7d5c7fd7634 | Expand control flow or make types explicit. `map` → `commit_signatures [ i ] ; sigs . push` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -49,3+65,0` | [port, T8] | 84591b4d901f80415182c42d | Expand control flow or make types explicit. `∣ s ∣` → ∅ |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -73,0+86,11` | [port, T8] | 97beaf42ceac9bbe3b65f439 | Expand control flow or make types explicit. ∅ → `; i += 1 ; } CommitCertificate { height : self` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -74,1+98,3` | [port, T1] | d1ea3ae4ff92bede65b0c46d | Apply the host type and equality laws. `collect` → `height . clone` |
| `types.rs: ExtendedCommitCertificate::trim_vote_extensions -77,0+103,20` | [port, T9] | a120732b5e458a40263463ee | Write out defaults, copies or vector construction. ∅ → `, round : self . round , value … ignatures : sigs` |
| `types.rs: ExtendedCommitCertificate::vote_extensions -1,72+1,0` | [port, T14] | 0b1f6294840a76293b5975f0 | See the omission and its reason above |
| `types.rs: ExtendedCommitSignature::new -12,0+12,2` | [port, T1] | 123f2e2588be6a0041cb5b4d | Apply the host type and equality laws. ∅ → `Ctx ::` |
| `types.rs: ExtendedCommitSignature::new -13,3+15,0` | [port, T1] | 66b7d552980286b9c8ab0e3a | Apply the host type and equality laws. `< Ctx >` → ∅ |
| `types.rs: NilOrVal::as_ref -1,39+1,0` | [port, T14] | 8ce2eee7bc15220c57c6fcc1 | See the omission and its reason above |
| `types.rs: NilOrVal::clone -1,0+1,39` | [port, T9] | 1de70154c40669cb84aed711 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  …  clone ( ) ) } }` |
| `types.rs: NilOrVal::cloned -1,46+1,0` | [port, T14] | f9820fa11164380b803ed854 | See the omission and its reason above |
| `types.rs: NilOrVal::eq -1,0+1,61` | [port, T9] | 1dbd4cbdeeebdd22f842b197 | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel … , _ => false } }` |
| `types.rs: NilOrVal::is_nil -1,19+1,0` | [port, T14] | 5739b1d58ec64020773f7984 | See the omission and its reason above |
| `types.rs: NilOrVal::is_val -1,22+1,0` | [port, T14] | 5df73fa31468a3801501b7e1 | See the omission and its reason above |
| `types.rs: NilOrVal::map -1,56+1,0` | [port, T14] | 25d48f2aa987c5df9f2b12b9 | See the omission and its reason above |
| `types.rs: NilOrVal::value_or_default -1,36+1,0` | [port, T14] | 7e32164480c8bfb373a7d79f | See the omission and its reason above |
| `types.rs: Option::clone -1,0+1,31` | [port, T9] | 2628d32a121aca1a61a17bc4 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  … None => None } }` |
| `types.rs: Option::eq -1,0+1,53` | [port, T9] | eed0313ffc8ce907b1db0238 | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel … , _ => false } }` |
| `types.rs: PolkaCertificate::new -35,1+35,10` | [port, T9] | 4416b03301c9797d1b92ea9c | Write out defaults, copies or vector construction. `polka_signatures` → `mut sigs : Vec < PolkaSignature < Ctx > >` |
| `types.rs: PolkaCertificate::new -37,0+46,17` | [port, T8, T9] | fb03cf54e2df215db3c72a03 | Expand control flow or make types explicit and write out defaults, copies or vector construction. ∅ → `Vec :: new ( ) ; let mut i : usize = 0 ; while i <` |
| `types.rs: PolkaCertificate::new -39,1+65,1` | [port, T8] | ca5d671251629f23aee6303c | Expand control flow or make types explicit. `into_iter` → `len` |
| `types.rs: PolkaCertificate::new -42,4+68,2` | [port, T8] | 26af29f0a3e180e56c6b9fa2 | Expand control flow or make types explicit. `. filter ( ∣` → `{ let` |
| `types.rs: PolkaCertificate::new -47,5+71,11` | [port, T8] | 8245836e97729268e6933844 | Expand control flow or make types explicit. `∣ { matches ! (` → `= & votes [ i ] ; let same = match` |
| `types.rs: PolkaCertificate::new -57,1+87,1` | [port, T8] | 5ddc4366c9dfb9615b8cab6f | Expand control flow or make types explicit. `,` → `{` |
| `types.rs: PolkaCertificate::new -64,1+94,1` | [port, T8] | 2412c6ebd5e75748593b22a9 | Expand control flow or make types explicit. `if` → `=>` |
| `types.rs: PolkaCertificate::new -66,1+96,3` | [port, T1] | fa6971a55eb21ec5a461fb01 | Apply the host type and equality laws. `==` → `. eq (` |
| `types.rs: PolkaCertificate::new -70,0+102,10` | [port, T8] | 78caa93137eb8f2f36265d19 | Expand control flow or make types explicit. ∅ → `, NilOrVal :: Nil => false } ; if same` |
| `types.rs: PolkaCertificate::new -94,1+136,4` | [port, T1] | b93c97a48469ab3ebe13d908 | Apply the host type and equality laws. `==` → `. eq ( &` |
| `types.rs: PolkaCertificate::new -96,1+141,0` | [port, T8] | daca8f1700f1b681dc2765b7 | Expand control flow or make types explicit. `}` → ∅ |
| `types.rs: PolkaCertificate::new -98,0+142,2` | [port, T8] | 195aa428d75f7f9890964566 | Expand control flow or make types explicit. ∅ → `{ sigs` |
| `types.rs: PolkaCertificate::new -99,1+145,1` | [port, T8] | 62f6fa797801ac9d82c1fa6f | Expand control flow or make types explicit. `map` → `push` |
| `types.rs: PolkaCertificate::new -101,4+147,0` | [port, T8] | 776813cab6bc22861c60c8d3 | Expand control flow or make types explicit. `∣ signed_vote ∣ {` → ∅ |
| `types.rs: PolkaCertificate::new -109,1+151,1` | [port, T8] | 239b21d476c6b1fd14befc97 | Expand control flow or make types explicit. `signed_vote` → `vote` |
| `types.rs: PolkaCertificate::new -119,1+161,1` | [port, T8] | 239b21d476c6b1fd14befc97 | Expand control flow or make types explicit. `signed_vote` → `vote` |
| `types.rs: PolkaCertificate::new -122,3+164,0` | [port, T8] | 999497cb68b6d87df159bf66 | Expand control flow or make types explicit. `) } )` → ∅ |
| `types.rs: PolkaCertificate::new -126,1+165,1` | [port, T1] | 1658b8ad8502705ca09cd6ba | Apply the host type and equality laws. `collect` → `clone` |
| `types.rs: PolkaCertificate::new -129,0+168,2` | [port, T8] | 82c8d3ae842573bcc237b9bf | Expand control flow or make types explicit. ∅ → `) )` |
| `types.rs: PolkaCertificate::new -130,0+171,6` | [port, T8] | 8beb713255bcacdc07e0d27f | Expand control flow or make types explicit. ∅ → `} i += 1 ; }` |
| `types.rs: PolkaCertificate::new -139,0+186,2` | [port, T9] | fa17209527c8017f29ed1826 | Write out defaults, copies or vector construction. ∅ → `: sigs` |
| `types.rs: PolkaCertificate::votes -13,2+13,1` | [port, T9] | 1d416aa05f8ed814aa8a6c7a | Write out defaults, copies or vector construction. `impl Iterator` → `Vec` |
| `types.rs: PolkaCertificate::votes -16,2+15,0` | [port, T9] | cc15dc5c9c6cf374df685f6f | Write out defaults, copies or vector construction. `Item =` → ∅ |
| `types.rs: PolkaCertificate::votes -23,2+20,0` | [port, T9] | 09b1782f8c56c43250bf499f | Write out defaults, copies or vector construction. `+ 'a` → ∅ |
| `types.rs: PolkaCertificate::votes -26,0+21,29` | [port, T9] | ae6329bb7955739ae43aadfc | Write out defaults, copies or vector construction. ∅ → `let mut out : Vec < SignedVote …  = 0 ; while i <` |
| `types.rs: PolkaCertificate::votes -30,1+54,1` | [port, T8] | 1d15f5ad2e3a7528e9ef464a | Expand control flow or make types explicit. `iter` → `len` |
| `types.rs: PolkaCertificate::votes -33,0+57,6` | [port, T8] | de0dc0bf340a0e7ad8d58ad7 | Expand control flow or make types explicit. ∅ → `{ let polka_signature = & self` |
| `types.rs: PolkaCertificate::votes -34,7+64,5` | [port, T8] | 72249c7a3373a642aa7da956 | Expand control flow or make types explicit. `map ( move ∣ polka_signature ∣ {` → `polka_signatures [ i ] ;` |
| `types.rs: PolkaCertificate::votes -44,2+72,0` | [port, T2] | bd5ffaedcc62dfd4586a54c1 | Use the corresponding record field or constructor. `ctx .` → ∅ |
| `types.rs: PolkaCertificate::votes -48,0+74,2` | [port, T2] | 8ea7a3c8bb593eef0ebbfefc | Use the corresponding record field or constructor. ∅ → `ctx ,` |
| `types.rs: PolkaCertificate::votes -51,0+79,4` | [port, T1] | 8d1b0650e4c19b5911a00e8b | Apply the host type and equality laws. ∅ → `. clone ( )` |
| `types.rs: PolkaCertificate::votes -78,1+110,5` | [port, T9] | b1127ce483d589b807b39233 | Write out defaults, copies or vector construction. `SignedVote` → `out . push ( SignedMessage` |
| `types.rs: PolkaCertificate::votes -92,0+128,6` | [port, T8] | 37490a37042a15be68e8d2d0 | Expand control flow or make types explicit. ∅ → `) ; i += 1 ;` |
| `types.rs: PolkaCertificate::votes -93,1+135,1` | [port, T9] | e837bb8dd03d832dab7b1160 | Write out defaults, copies or vector construction. `)` → `out` |
| `types.rs: PolkaSignature::new -12,0+12,2` | [port, T1] | 123f2e2588be6a0041cb5b4d | Apply the host type and equality laws. ∅ → `Ctx ::` |
| `types.rs: PolkaSignature::new -13,3+15,0` | [port, T1] | 66b7d552980286b9c8ab0e3a | Apply the host type and equality laws. `< Ctx >` → ∅ |
| `types.rs: Proposal::clone -1,0+1,54` | [port, T9] | 80c7a051de67777c318190d2 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  …  . clone ( ) } }` |
| `types.rs: Proposal::eq -1,0+1,66` | [port, T9] | 1bf3544432cf6d3d01b49888 | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel … ator_address ) }` |
| `types.rs: Proposal::height -8,0+8,1` | [port, T2] | cbd94b019d0678181717328d | Use the corresponding record field or constructor. ∅ → `&` |
| `types.rs: Proposal::height -11,1+12,6` | [port, T2] | 745bc004ef7af5d2580955dc | Use the corresponding record field or constructor. `;` → `{ & self . height }` |
| `types.rs: Proposal::pol_round -9,1+9,5` | [port, T2] | 5246294d583991508435c6bb | Use the corresponding record field or constructor. `;` → `{ self . pol_round }` |
| `types.rs: Proposal::round -9,1+9,5` | [port, T2] | df844781df4ad3f9ae63bc39 | Use the corresponding record field or constructor. `;` → `{ self . round }` |
| `types.rs: Proposal::take_value -1,10+1,0` | [port, T14] | 92799e7917dfa58ff9cd7a91 | See the omission and its reason above |
| `types.rs: Proposal::validator_address -12,1+12,6` | [port, T2] | 12380eabaf0acaa15d6fd942 | Use the corresponding record field or constructor. `;` → `{ & self . validator_address }` |
| `types.rs: Proposal::value -12,1+12,6` | [port, T2] | feadaface64b39769649cfa5 | Use the corresponding record field or constructor. `;` → `{ & self . value }` |
| `types.rs: Round::as_u32 -1,35+1,0` | [port, T14] | 4715cf3e9fbe0ffd4a6b7ec5 | See the omission and its reason above |
| `types.rs: Round::clone -1,0+1,12` | [port, T9] | 9d1bbe68f84d20862b4df55e | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self { * self }` |
| `types.rs: Round::cmp -1,32+1,0` | [port, T14] | cd6f681b9b943f2aa157cb1e | See the omission and its reason above |
| `types.rs: Round::eq -1,0+1,20` | [port, T9] | b060a79811c9955eea7ae943 | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel … elf == * other }` |
| `types.rs: Round::fmt -1,33+1,0` | [port, T14] | 1253cb0f69a2d5b18bff0e41 | See the omission and its reason above |
| `types.rs: Round::increment -35,0+35,1` | [port, T9] | 08298c618c152db89de24ae3 | Write out defaults, copies or vector construction. ∅ → `*` |
| `types.rs: Round::le -1,0+1,26` | [port, T9] | ae65b86afea691b0a890469d | Write out defaults, copies or vector construction. ∅ → `fn le ( & self , other : & Rou … r . as_i64 ( ) }` |
| `types.rs: Round::lt -1,0+1,26` | [port, T9] | 05dfd72a4cfd4aa226e10c00 | Write out defaults, copies or vector construction. ∅ → `fn lt ( & self , other : & Rou … r . as_i64 ( ) }` |
| `types.rs: Round::or -1,33+1,0` | [port, T14] | 7c39a8664bfda57328a48173 | See the omission and its reason above |
| `types.rs: Round::or_else -1,40+1,0` | [port, T14] | 733f8a37932bec1b7458157f | See the omission and its reason above |
| `types.rs: Round::partial_cmp -1,29+1,0` | [port, T14] | 7b8ae9bf97f61650db9fb608 | See the omission and its reason above |
| `types.rs: Round From<Option<u32>>::from -1,35+1,0` | [port, T14] | d1e771c558cc8f958d498228 | See the omission and its reason above |
| `types.rs: Round From<i64>::from -1,46+1,0` | [port, T14] | 63f5ef24fa79c2e6a95416b8 | See the omission and its reason above |
| `types.rs: Round From<u32>::from -1,17+1,0` | [port, T14] | 551015cce4cd123f784efa8e | See the omission and its reason above |
| `types.rs: RoundCertificate::new_from_votes -31,9+31,3` | [port, T9] | 4bf97d628edb3ec8c96847e3 | Write out defaults, copies or vector construction. `RoundCertificate { height , ro … round_signatures` → `let mut sigs` |
| `types.rs: RoundCertificate::new_from_votes -41,0+35,25` | [port, T9] | a1d3f42a64a90e52cf4c05e2 | Write out defaults, copies or vector construction. ∅ → `Vec < RoundSignature < Ctx > > …  = 0 ; while i <` |
| `types.rs: RoundCertificate::new_from_votes -43,1+62,1` | [port, T8] | ca5d671251629f23aee6303c | Expand control flow or make types explicit. `into_iter` → `len` |
| `types.rs: RoundCertificate::new_from_votes -46,0+65,11` | [port, T8] | dd57b244e11cd8b75feb8bfa | Expand control flow or make types explicit. ∅ → `{ let v = & votes [ i ] ; sigs` |
| `types.rs: RoundCertificate::new_from_votes -47,1+77,1` | [port, T8] | 62f6fa797801ac9d82c1fa6f | Expand control flow or make types explicit. `map` → `push` |
| `types.rs: RoundCertificate::new_from_votes -49,4+79,0` | [port, T8] | 56c78a79339bd2f2982d6ed6 | Expand control flow or make types explicit. `∣ v ∣ {` → ∅ |
| `types.rs: RoundCertificate::new_from_votes -86,3+112,0` | [port, T8] | 999497cb68b6d87df159bf66 | Expand control flow or make types explicit. `) } )` → ∅ |
| `types.rs: RoundCertificate::new_from_votes -90,1+113,1` | [port, T1] | 1658b8ad8502705ca09cd6ba | Apply the host type and equality laws. `collect` → `clone` |
| `types.rs: RoundCertificate::new_from_votes -93,0+116,19` | [port, T8, T9] | 905f222581b4431e6cac9c4f | Expand control flow or make types explicit and write out defaults, copies or vector construction. ∅ → `) ) ; i += 1 ; } RoundCertific … ignatures : sigs` |
| `types.rs: RoundCertificate::votes -1,132+1,0` | [port, T14] | 183787c3b1c971a38d762a96 | See the omission and its reason above |
| `types.rs: RoundSignature::new -26,0+26,2` | [port, T2] | 46b088e1ad804cfc4495fac7 | Use the corresponding record field or constructor. ∅ → `Ctx ::` |
| `types.rs: RoundSignature::new -27,3+29,0` | [port, T2] | 334cf208e95e885525481e12 | Use the corresponding record field or constructor. `< Ctx >` → ∅ |
| `types.rs: SignedMessage::as_ref -1,35+1,0` | [port, T14] | ea4fa4b441c6d90c7cfcf910 | See the omission and its reason above |
| `types.rs: SignedMessage::clone -1,0+1,30` | [port, T9] | 6853062350e6dacbdc447181 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  …  . clone ( ) } }` |
| `types.rs: SignedMessage::deref -1,17+1,0` | [port, T14] | 764be7c9b059bf5585d93962 | See the omission and its reason above |
| `types.rs: SignedMessage::eq -1,0+1,36` | [port, T9] | 40eb35566f0ad32007449a20 | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel …  . signature ) }` |
| `types.rs: SignedMessage::map -1,50+1,0` | [port, T14] | e483b5d3bc6f37a9533a07eb | See the omission and its reason above |
| `types.rs: SignedMessage::new -10,0+10,2` | [port, T2] | 46b088e1ad804cfc4495fac7 | Use the corresponding record field or constructor. ∅ → `Ctx ::` |
| `types.rs: SignedMessage::new -11,3+13,0` | [port, T2] | 334cf208e95e885525481e12 | Use the corresponding record field or constructor. `< Ctx >` → ∅ |
| `types.rs: ThresholdParam::is_met -21,0+21,2` | [port, T8] | 76b3fc6c5feaa24842bfc5f9 | Expand control flow or make types explicit. ∅ → `weight as` |
| `types.rs: ThresholdParam::is_met -22,5+24,0` | [port, T8] | ee70e3b7eb1dd416758221a8 | Expand control flow or make types explicit. `:: from ( weight )` → ∅ |
| `types.rs: ThresholdParam::is_met -28,4+25,0` | [port, T8] | 854548f7fa569443df2eee00 | Expand control flow or make types explicit. `u128 :: from (` → ∅ |
| `types.rs: ThresholdParam::is_met -35,1+28,2` | [port, T8] | 21e749de7e0d46ae6beb4ae2 | Expand control flow or make types explicit. `)` → `as u128` |
| `types.rs: ThresholdParam::is_met -40,0+34,2` | [port, T8] | 55a18e3f84c0d5b6c1f95627 | Expand control flow or make types explicit. ∅ → `total as` |
| `types.rs: ThresholdParam::is_met -41,5+37,0` | [port, T8] | 27ef287c05da8bca607c64fa | Expand control flow or make types explicit. `:: from ( total )` → ∅ |
| `types.rs: ThresholdParam::is_met -47,4+38,0` | [port, T8] | 854548f7fa569443df2eee00 | Expand control flow or make types explicit. `u128 :: from (` → ∅ |
| `types.rs: ThresholdParam::is_met -54,1+41,2` | [port, T8] | 21e749de7e0d46ae6beb4ae2 | Expand control flow or make types explicit. `)` → `as u128` |
| `types.rs: ThresholdParam::min_expected -15,1+15,1` | [port, T8] | 0ee530de3dadac2b25a6690b | Expand control flow or make types explicit. `min` → `n` |
| `types.rs: ThresholdParam::min_expected -17,12+17,0` | [port, T8] | 1e141c282825d99c0dcd2fee | Expand control flow or make types explicit. `( u128 :: from ( total ) * u128 :: from (` → ∅ |
| `types.rs: ThresholdParam::min_expected -32,5+20,1` | [port, T11] | 6be1e6d642c5cd420a57ad02 | The precondition or invariant rules out this panic. `) ) . checked_div (` → `as` |
| `types.rs: ThresholdParam::min_expected -38,3+22,4` | [port, T8] | b6b105875d8d507fff7e17be | Expand control flow or make types explicit. `:: from (` → `; let d =` |
| `types.rs: ThresholdParam::min_expected -44,7+29,18` | [port, T11] | ffb56c46aeb54d27ec16d4b1 | The precondition or invariant rules out this panic. `) ) . expect ( "denominator must not be zero" )` → `as u128 ; let prod = total as  … t min = prod / d` |
| `types.rs: ThresholdParam::min_expected -54,4+50,1` | [port, T8] | 4e9eb3bfe73efecb7173d04e | Expand control flow or make types explicit. `VotingPower :: try_from (` → `if` |
| `types.rs: ThresholdParam::min_expected -59,5+52,2` | [port, T8] | 86457fd1fd59a4daaba44409 | Expand control flow or make types explicit. `) . unwrap_or ( VotingPower` → `> u64` |
| `types.rs: ThresholdParam::min_expected -66,1+56,6` | [port, T8] | ca5618407ae1b18a9ed03e75 | Expand control flow or make types explicit. `)` → `as u128 { u64 :: MAX` |
| `types.rs: ThresholdParam::min_expected -68,0+63,7` | [port, T8] | 704bafade86639d72d3aec36 | Expand control flow or make types explicit. ∅ → `else { min as u64 } }` |
| `types.rs: ThresholdParams::default -14,1+14,6` | [port, T9] | 5ce3762e6ba4249fd15b3c02 | Write out defaults, copies or vector construction. `TWO_F_PLUS_ONE` → `new ( 2 , 3 )` |
| `types.rs: ThresholdParams::default -20,1+25,6` | [port, T9] | 1280a6777990e6bf8bc06d82 | Write out defaults, copies or vector construction. `F_PLUS_ONE` → `new ( 1 , 3 )` |
| `types.rs: Timeout::finalize_height -1,29+1,0` | [port, T14] | 603c5d8e5c63f81fa086f6f1 | See the omission and its reason above |
| `types.rs: Timeout::fmt -1,38+1,0` | [port, T14] | 5c8cbc3b69bed992693e2fe9 | See the omission and its reason above |
| `types.rs: Timeout::new -1,22+1,0` | [port, T14] | 9a9acfc4646f9f54ad4f1ac5 | See the omission and its reason above |
| `types.rs: Timeout::precommit -1,22+1,0` | [port, T14] | e77584c5ccd77614d6cef382 | See the omission and its reason above |
| `types.rs: Timeout::prevote -1,22+1,0` | [port, T14] | 74fc8e8a762f16d54fde5c01 | See the omission and its reason above |
| `types.rs: Timeout::propose -1,22+1,0` | [port, T14] | f512505acbc402faa690717e | See the omission and its reason above |
| `types.rs: Timeout::rebroadcast -1,22+1,0` | [port, T14] | 3a1c4ea3d569c577a94d200c | See the omission and its reason above |
| `types.rs: Validator::address -9,4+9,7` | [port, T2] | a22981f836eddddedbdbaf23 | Use the corresponding record field or constructor. `Ctx :: Address ;` → `A { & self . address }` |
| `types.rs: Validator::public_key -1,13+1,0` | [port, T14] | ac6d0663d0472505b68b6e07 | See the omission and its reason above |
| `types.rs: Validator::voting_power -9,1+9,5` | [port, T2] | 0d71b86a33b9cab2f2212fe5 | Use the corresponding record field or constructor. `;` → `{ self . voting_power }` |
| `types.rs: ValidatorSet::count -1,9+1,0` | [port, T14] | d80c147a687e7370c0fe05db | See the omission and its reason above |
| `types.rs: ValidatorSet::get_by_address -1,25+1,0` | [port, T14] | 6b7c95b12dc952096b847e74 | See the omission and its reason above |
| `types.rs: ValidatorSet::get_by_index -1,22+1,0` | [port, T14] | 55691b09e53177f0319ffa06 | See the omission and its reason above |
| `types.rs: ValidatorSet::iter -1,40+1,0` | [port, T14] | bf654a0eb07948b34bc496b3 | See the omission and its reason above |
| `types.rs: ValidatorSet::total_voting_power -1,9+1,0` | [port, T14] | 9e5b25aea590ac3f52178b2f | See the omission and its reason above |
| `types.rs: Validity::from_bool -1,24+1,0` | [port, T14] | 63510467a5e30750da5bbb54 | See the omission and its reason above |
| `types.rs: Validity::is_invalid -1,14+1,0` | [port, T14] | 696a65168940c171d8c1d31c | See the omission and its reason above |
| `types.rs: Validity::to_bool -1,14+1,0` | [port, T14] | c4ed8e60eb34602528c344a8 | See the omission and its reason above |
| `types.rs: Value::id -1,11+1,0` | [port, T14] | 1e264cbd15ed4bfdeaf0eb99 | See the omission and its reason above |
| `types.rs: ValueOrigin::is_consensus -1,19+1,0` | [port, T14] | a25f07aacfe2428ba681c465 | See the omission and its reason above |
| `types.rs: ValueOrigin::is_sync -1,19+1,0` | [port, T14] | 671cdefb17520ecc9b13239b | See the omission and its reason above |
| `types.rs: ValuePayload::include_parts -1,18+1,0` | [port, T14] | 9abed618f15bb48791de1266 | See the omission and its reason above |
| `types.rs: ValuePayload::proposal_only -1,19+1,0` | [port, T14] | c0805d28a8b1e87d969663e3 | See the omission and its reason above |
| `types.rs: ValueResponse::new -1,30+1,0` | [port, T14] | c40b3845c1bf8f6ca7d26356 | See the omission and its reason above |
| `types.rs: Vote::clone -1,0+1,64` | [port, T9] | 32093b125c543257156823b8 | Write out defaults, copies or vector construction. ∅ → `fn clone ( & self ) -> Self {  …  . clone ( ) } }` |
| `types.rs: Vote::eq -1,0+1,78` | [port, T9] | e6db2e506799de26a1e4ee7e | Write out defaults, copies or vector construction. ∅ → `fn eq ( & self , other : & Sel …  . extension ) }` |
| `types.rs: Vote::extend -15,1+15,14` | [port, T2] | e969102c8830670d356a1b8d | Use the corresponding record field or constructor. `;` → `{ Self { extension : Some ( extension ) , .. self } }` |
| `types.rs: Vote::extension -16,1+16,9` | [port, T2] | 1c551553526f01df3b874e73 | Use the corresponding record field or constructor. `;` → `{ self . extension . as_ref ( ) }` |
| `types.rs: Vote::height -8,0+8,1` | [port, T2] | cbd94b019d0678181717328d | Use the corresponding record field or constructor. ∅ → `&` |
| `types.rs: Vote::height -11,1+12,6` | [port, T2] | 745bc004ef7af5d2580955dc | Use the corresponding record field or constructor. `;` → `{ & self . height }` |
| `types.rs: Vote::round -9,1+9,5` | [port, T2] | df844781df4ad3f9ae63bc39 | Use the corresponding record field or constructor. `;` → `{ self . round }` |
| `types.rs: Vote::take_extension -1,16+1,0` | [port, T14] | 4ee29ba5432a62576a427b1d | See the omission and its reason above |
| `types.rs: Vote::take_value -1,19+1,0` | [port, T14] | fe34f31035a316cd253c78b9 | See the omission and its reason above |
| `types.rs: Vote::validator_address -12,1+12,6` | [port, T2] | 12380eabaf0acaa15d6fd942 | Use the corresponding record field or constructor. `;` → `{ & self . validator_address }` |
| `types.rs: Vote::value -11,0+11,1` | [port, T2] | 372b821f3f257ed4fd4af214 | Use the corresponding record field or constructor. ∅ → `ValueId` |
| `types.rs: Vote::value -13,4+14,0` | [port, T2] | 077723ad25e4c678e738f8d6 | Use the corresponding record field or constructor. `:: Value as Value` → ∅ |
| `types.rs: Vote::value -18,2+15,0` | [port, T2] | b900a2cc93335befe0808492 | Use the corresponding record field or constructor. `:: Id` → ∅ |
| `types.rs: Vote::value -21,1+16,6` | [port, T2] | feadaface64b39769649cfa5 | Use the corresponding record field or constructor. `;` → `{ & self . value }` |
| `types.rs: Vote::vote_type -9,1+9,5` | [port, T2] | ea454804ee243ea6230e6187 | Use the corresponding record field or constructor. `;` → `{ self . typ }` |
| `types.rs: const F_PLUS_ONE -1,13+1,0` | [port, T14] | 1aff9c65d60a3f0de55cd917 | See the omission and its reason above |
| `types.rs: const TWO_F_PLUS_ONE -1,13+1,0` | [port, T14] | 8949689332b16763fab67724 | See the omission and its reason above |
| `types.rs: const ZERO -1,11+1,0` | [port, T14] | b0d59722c0047bc3cf0f88d0 | See the omission and its reason above |
| `types.rs: enum CertificateError -1,113+1,0` | [port, T14] | 37ad87008fd29daed8920e24 | See the omission and its reason above |
| `types.rs: enum ValueOrigin -1,7+1,0` | [port, T14] | c7356373802aabd0f7444100 | See the omission and its reason above |
| `types.rs: enum ValuePayload -1,7+1,0` | [port, T14] | 73b57f554b0a4e55d62fc8e3 | See the omission and its reason above |
| `types.rs: struct Proposal -1,0+1,32` | [port, T2] | db7c2a62e5332a4b59129cde | Use the corresponding record field or constructor. ∅ → `struct Proposal < Ctx > { heig … Ctx :: Address }` |
| `types.rs: struct Validator -1,0+1,14` | [port, T2] | b40499e47f35bc3658eda39d | Use the corresponding record field or constructor. ∅ → `struct Validator < _0 > { addr …  : VotingPower }` |
| `types.rs: struct ValueResponse -1,21+1,0` | [port, T14] | 9781dd22c38511dba7c997c9 | See the omission and its reason above |
| `types.rs: struct Vote -1,0+1,46` | [port, T2] | 3a7aa1a66053ec1aa34dfd30 | Use the corresponding record field or constructor. ∅ → `struct Vote < Ctx > { typ : Vo … sion < Ctx > > }` |
| `types.rs: type Address -4,1+4,1` | [port, T1] | edbded8f693b34e18e91a5dd | Apply the host type and equality laws. `Address` → `Leaf` |
| `types.rs: type Extension -4,1+4,1` | [port, T1] | 613c9be036d7a616d7a170bd | Apply the host type and equality laws. `Extension` → `Leaf` |
| `types.rs: type Id -4,13+4,1` | [port, T1] | aabccbaa802aecbc30248c47 | Apply the host type and equality laws. `Clone + Debug + Display + Eq + Ord + Send + Sync` → `Leaf` |
| `types.rs: type PrivateKey -1,19+1,0` | [port, T14] | 91907059b0dc796d30ad1f00 | See the omission and its reason above |
| `types.rs: type Proposal -1,7+1,0` | [port, T14] | 41baec075828176f2502fa91 | See the omission and its reason above |
| `types.rs: type ProposalPart -1,7+1,0` | [port, T14] | be418b27aee489208347be70 | See the omission and its reason above |
| `types.rs: type PublicKey -1,19+1,0` | [port, T14] | aa3e26b73dbbf58593ad18d0 | See the omission and its reason above |
| `types.rs: type Signature -3,17+3,2` | [port, T1] | 6c75be159c87c80d7e78df04 | Apply the host type and equality laws. `< Ctx > = < < Ctx as Context > … e > :: Signature` → `: Leaf` |
| `types.rs: type SigningScheme -1,4+1,0` | [port, T14] | c2d95ede53a93601b37dfc4a | See the omission and its reason above |
| `types.rs: type Target -1,4+1,0` | [port, T14] | 541e72aed917122252ce0c49 | See the omission and its reason above |
| `types.rs: type Timeouts -1,7+1,0` | [port, T14] | 5fc0b33cfe5cfdcce7f18794 | See the omission and its reason above |
| `types.rs: type Validator -1,7+1,0` | [port, T14] | 47e744bed369ab6368e4cb16 | See the omission and its reason above |
| `types.rs: type ValidatorSet -7,0+7,2` | [port, T2] | a65f23f901838f62b4180e95 | Use the corresponding record field or constructor. ∅ → `:: Address` |
| `types.rs: type Vote -1,7+1,0` | [port, T14] | e40222885c2093212ae807fa | See the omission and its reason above |
| `map.rs: VecMap::get -1,0+1,49` | [port, T5] | c84b317ed1769d64d187543a | Use the unique-key vector representation. ∅ → `fn get ( & self , k : & K ) -> … None => None } }` |
| `map.rs: VecMap::insert -1,0+1,61` | [port, T5] | 576a4ac7a46a02c0426b135c | Use the unique-key vector representation. ∅ → `fn insert ( & mut self , k : K …  ( k , v ) ) } }` |
| `map.rs: VecMap::new -1,0+1,18` | [port, T5] | 02bd2f1fec261b5934093184 | Use the unique-key vector representation. ∅ → `fn new ( ) -> Self { VecMap {  … c :: new ( ) } }` |
| `map.rs: VecMap::position -1,0+1,63` | [port, T5] | 31b8911a115ef3db3edc5c27 | Use the unique-key vector representation. ∅ → `fn position ( & self , k : & K …  += 1 ; } None }` |
| `map.rs: VecMap::remove -1,0+1,57` | [port, T5] | 61645dd60a6a6526882bd996 | Use the unique-key vector representation. ∅ → `fn remove ( & mut self , k : & … None => None } }` |
| `map.rs: VecSet::contains -1,0+1,57` | [port, T5] | 4f5c8ccb2864aae23820cec5 | Use the unique-key vector representation. ∅ → `fn contains ( & self , k : & K … += 1 ; } false }` |
| `map.rs: VecSet::insert -1,0+1,38` | [port, T5] | 92559467ce6fad5606935ecc | Use the unique-key vector representation. ∅ → `fn insert ( & mut self , k : K … h ( k ) ; true }` |
| `map.rs: VecSet::new -1,0+1,18` | [port, T5] | 3bce7a71c5abdc1a06714ea2 | Use the unique-key vector representation. ∅ → `fn new ( ) -> Self { VecSet {  … c :: new ( ) } }` |
| `map.rs: struct VecMap -1,0+1,19` | [port, T5] | 07b95c2fa9ee7864b1250ea1 | Use the unique-key vector representation. ∅ → `struct VecMap < _0 , _1 > { en …  ( _0 , _1 ) > }` |
| `map.rs: struct VecSet -1,0+1,13` | [port, T5] | 8095098fe1c86b95fe19928d | Use the unique-key vector representation. ∅ → `struct VecSet < _0 > { items : Vec < _0 > }` |

### Source lines

This index also covers text outside the normalized comparison. Each tag applies to the whole contiguous change, including removed lines. T13 and T15 cover proof and source structure. For the specific executable changes inside each range use the preceding token rows.
In `types.rs`, upstream line numbers count across the eleven files in the order in `FILES`. Use `--lines` in place of `--show` to see the exact lines. The 24 explicitly excluded files are outside this comparison.

| Site and ranges | Tags | Digest | Review |
|---|---|---|---|
| `driver/driver.rs -1,4+1,31` | [port, T5, T15] | 2c2919e094bcaef7c5e08e81 | `use alloc::collections::BTreeSet; use alloc::vec; use allo` → `use vstd::prelude::*; use super::super::reference::*; use ` |
| `driver/driver.rs -6,18+33,1` | [port, T13] | 6a6a4b8d60144a68408d6d10 | `use malachitebft_core_state_machine::input::Input as Round` → `verus! {` |
| `driver/driver.rs -26,4+36,2` | [port, T15] | 554765a1cf731270c25625ae | `pub struct Driver<Ctx> where Ctx: Context, {` → `pub struct Driver<Ctx: Context> {` |
| `driver/driver.rs -32,1+40,1` | [port, T15] | bd93c25fffaa61feecf1a7ce | `pub(crate) ctx: Ctx,` → `pub ctx: Ctx,` |
| `driver/driver.rs -35,1+43,1` | [port, T15] | 351769418d0757528da74a5d | `address: Ctx::Address,` → `pub address: Ctx::Address,` |
| `driver/driver.rs -38,1+46,1` | [port, T15] | 4ab319b1701ae1ff5d64a9b7 | `threshold_params: ThresholdParams,` → `pub threshold_params: ThresholdParams,` |
| `driver/driver.rs -41,1+49,1` | [port, T15] | bcd07877a5048759e8256c26 | `validator_set: Ctx::ValidatorSet,` → `pub validator_set: Ctx::ValidatorSet,` |
| `driver/driver.rs -44,1+52,1` | [port, T15] | d693048b1796dc1dd973e103 | `proposer: Option<Ctx::Address>,` → `pub proposer: Option<Ctx::Address>,` |
| `driver/driver.rs -47,1+55,1` | [port, T15] | 5dda9534a1dd86d0d175c7e8 | `pub(crate) proposal_keeper: ProposalKeeper<Ctx>,` → `pub proposal_keeper: ProposalKeeper<Ctx>,` |
| `driver/driver.rs -50,1+58,1` | [port, T15] | ddd3fd82cbbbcd89ac29b6ed | `pub(crate) vote_keeper: VoteKeeper<Ctx>,` → `pub vote_keeper: VoteKeeper<Ctx>,` |
| `driver/driver.rs -53,1+61,1` | [port, T15] | 0a4fcdbe348e4f84c4c6ab4d | `pub(crate) round_state: RoundState<Ctx>,` → `pub round_state: RoundState<Ctx>,` |
| `driver/driver.rs -57,1+65,1` | [port, T15] | f9b46df001a52ea84a450ed7 | `pending_inputs: Vec<(Round, RoundInput<Ctx>)>,` → `pub pending_inputs: Vec<(Round, RoundInput<Ctx>)>,` |
| `driver/driver.rs -59,2+67,2` | [port, T15] | 3db80f31b27a78c97c384c9d | `last_prevote: Option<Ctx::Vote>, last_precommit: Option<Ct` → `pub last_prevote: Option<Vote<Ctx>>, pub last_precommit: O` |
| `driver/driver.rs -64,0+72,6` | [port, T13, T15] | a90f83bf5353467add422cb6 | ∅ → `pub log: Tracked<GLog<Tm<Sh<Ctx>>>>, pub orderly: Ghost<bo` |
| `driver/driver.rs -66,3+80,59` | [port, T13, T15] | 04d0f0ae54536d9813ef7932 | `impl<Ctx> Driver<Ctx> where Ctx: Context,` → `pub open spec fn begun<Ctx: Context>(d: Driver<Ctx>, heigh` |
| `driver/driver.rs -70,0+140,297` | [port, T13, T15] | 5ddaa19c6f47ce2a7e6341cb | ∅ → `} proof fn lemma_threshold_input<Ctx: Context>(pk: Proposa` |
| `driver/driver.rs -74,7+441,6` | [port, T9, T13, T15] | c512c019e981928fa3577148 | `pub fn new( ctx: Ctx, height: Ctx::Height, validator_set: ` → `pub fn new(ctx: Ctx, height: Ctx::Height, validator_set: C` |
| `driver/driver.rs -83,0+449,1` | [port, T9, T13] | bbe3f0d6ff9b0d731201e814 | ∅ → `let ghost me = Me::<Sh<Ctx>> { addr: address, height, vals` |
| `driver/driver.rs -84,0+451,1` | [port, T9, T13] | 3e0aa1509dfaec61c52c9c81 | ∅ → `let tracked log = new_log::<Sh<Ctx>>(me);` |
| `driver/driver.rs -85,1+453,1` | [port, T9] | 591403266d139e7aa5b16345 | `Self {` → `let r = Self {` |
| `driver/driver.rs -94,1+462,1` | [port, T9] | c63668fce0967531e0c47b2d | `pending_inputs: vec![],` → `pending_inputs: Vec::new(),` |
| `driver/driver.rs -98,1+466,5` | [port, T9, T13] | d7794a49b3776398641d241c | `}` → `log: Tracked(log), orderly: Ghost(true), }; proof { lemma_` |
| `driver/driver.rs -102,1+474,7` | [port, T9, T13, T15] | 63c4de4a4a833f117cc276f9 | `pub fn move_to_height(&mut self, height: Ctx::Height, vali` → `pub fn move_to_height(&mut self, height: Ctx::Height, vali` |
| `driver/driver.rs -106,0+484,2` | [port, T9, T13] | 68a04c63651f2d56a5a308d6 | ∅ → `let ghost me = Me::<Sh<Ctx>> { addr: self.address, height,` |
| `driver/driver.rs -121,1+501,1` | [port, T9] | 30c1ae939374be574c39d676 | `self.pending_inputs = vec![];` → `self.pending_inputs = Vec::new();` |
| `driver/driver.rs -124,0+504,6` | [port, T9, T13, T15] | 5d076abd286bb4200bbfde74 | ∅ → `let tracked log = new_log::<Sh<Ctx>>(me); self.log = Track` |
| `driver/driver.rs -127,3+513,4` | [port, T1, T13, T15] | 9931657916406e595d7f38c7 | `pub fn height(&self) -> Ctx::Height { self.round_state.hei` → `pub fn height(&self) -> (r: Ctx::Height) ensures r == self` |
| `driver/driver.rs -132,3+519,3` | [port, T13] | 61593e443dbccc66139e129d | `pub fn round(&self) -> Round { self.round_state.round }` → `pub fn round(&self) -> (r: Round) ensures r == self.round_` |
| `driver/driver.rs -137,3+524,3` | [port, T13] | c8f637632ba2e68b1832b2cf | `pub fn step(&self) -> Step { self.round_state.step }` → `pub fn step(&self) -> (r: Step) ensures r == self.round_st` |
| `driver/driver.rs -142,3+529,3` | [port, T13] | cb54b5d2083c9059dc8d92a5 | `pub fn step_is_propose(&self) -> bool { self.round_state.s` → `pub fn step_is_propose(&self) -> (b: bool) ensures b == (s` |
| `driver/driver.rs -147,3+534,3` | [port, T13] | dfd03fcc449522e24bba313d | `pub fn step_is_prevote(&self) -> bool { self.round_state.s` → `pub fn step_is_prevote(&self) -> (b: bool) ensures b == (s` |
| `driver/driver.rs -152,3+539,3` | [port, T13] | e2a5b71c86fb145f00489fb2 | `pub fn step_is_precommit(&self) -> bool { self.round_state` → `pub fn step_is_precommit(&self) -> (b: bool) ensures b == ` |
| `driver/driver.rs -157,3+544,3` | [port, T13] | 52ccd3252dd3bce5dd5f191a | `pub fn step_is_commit(&self) -> bool { self.round_state.st` → `pub fn step_is_commit(&self) -> (b: bool) ensures b == (se` |
| `driver/driver.rs -162,3+549,3` | [port, T13] | 61c1be22a4fc8af02e734ccb | `pub fn valid_value(&self) -> Option<&RoundValue<Ctx::Value` → `pub fn valid_value(&self) -> (r: Option<&RoundValue<Ctx::V` |
| `driver/driver.rs -167,3+554,3` | [port, T13] | cc0062cfe35d87ab0bd03b9b | `pub fn votes(&self) -> &VoteKeeper<Ctx> { &self.vote_keepe` → `pub fn votes(&self) -> (r: &VoteKeeper<Ctx>) ensures *r ==` |
| `driver/driver.rs -171,3+558,10` | [port, T10, T13, T14, T15] | db5fd1d3d385b87903e484c9 | `pub fn votes_mut(&mut self) -> &mut VoteKeeper<Ctx> { &mut` → `pub fn detect_vote_equivocation(&mut self, vote: SignedVot`. Replace the general votes_mut borrow with the single evidence operation |
| `driver/driver.rs -177,9+571,13` | [port, T6, T8, T9, T13, T15] | e19e90d51cbb64b734a415a9 | `pub fn restore_precommits( &self, round: Round, value_id: ` → `pub fn restore_precommits(&self, round: Round, value_id: &` |
| `driver/driver.rs -189,3+587,3` | [port, T13] | 399dd68d84f8f6c82589637a | `pub fn proposals(&self) -> &ProposalKeeper<Ctx> { &self.pr` → `pub fn proposals(&self) -> (r: &ProposalKeeper<Ctx>) ensur` |
| `driver/driver.rs -194,3+592,3` | [port, T13] | d0561130993b1853bad26c62 | `pub fn round_state(&self) -> &RoundState<Ctx> { &self.roun` → `pub fn round_state(&self) -> (r: &RoundState<Ctx>) ensures` |
| `driver/driver.rs -199,5+597,8` | [port, T8, T13, T15] | 3fe1cddefa181f3a3c553eee | `pub fn decided_value(&self) -> Option<(Round, Ctx::Value)>` → `pub fn decided_value(&self) -> (r: Option<(Round, Ctx::Val` |
| `driver/driver.rs -207,3+608,3` | [port, T13] | 4152d14fa5454566ac535789 | `pub fn address(&self) -> &Ctx::Address { &self.address }` → `pub fn address(&self) -> (r: &Ctx::Address) ensures *r == ` |
| `driver/driver.rs -212,3+613,3` | [port, T13] | ea7992fbc9d172d6722ed348 | `pub fn validator_set(&self) -> &Ctx::ValidatorSet { &self.` → `pub fn validator_set(&self) -> (r: &Ctx::ValidatorSet) ens` |
| `driver/driver.rs -217,3+618,3` | [port, T13] | d6083c9ffd58e7712350fe65 | `pub fn proposer_address(&self) -> Option<&Ctx::Address> { ` → `pub fn proposer_address(&self) -> (r: Option<&Ctx::Address` |
| `driver/driver.rs -222,2+623,8` | [port, T13] | 1e01468d49ba2ee97cc49b66 | `pub fn take_proposal_evidence(&mut self) -> proposal_keepe` → `pub fn take_proposal_evidence(&mut self) -> (r: proposal_k` |
| `driver/driver.rs -231,6+638,8` | [port, T13] | 27385e1ae1520018a31c5f10 | `pub fn record_proposal_evidence( &mut self, existing: Sign` → `pub fn record_proposal_evidence(&mut self, existing: Signe` |
| `driver/driver.rs -240,2+649,8` | [port, T13] | be1b7eb812718a19068c066d | `pub fn take_vote_evidence(&mut self) -> malachitebft_core_` → `pub fn take_vote_evidence(&mut self) -> (r: VoteEvidenceMa` |
| `driver/driver.rs -245,1+660,8` | [port, T8, T13, T15] | 682b75afff9b471dc47c7260 | `pub fn get_proposer(&self) -> Result<&Ctx::Validator, Erro` → `pub fn get_proposer(&self) -> (r: Result<&Validator<Ctx::A` |
| `driver/driver.rs -247,6+669,11` | [port, T8, T13] | fd61c20b3e846c27d6ee6684 | `let proposer = self .validator_set .get_by_address(propose` → `let ghost p = powers(self.validator_set.vals()); match sel` |
| `driver/driver.rs -259,7+686,7` | [port, T13] | f68183997d972487ad53d0db | `pub fn commit_certificate( &self, round: Round, value_id: ` → `pub fn commit_certificate(&self, round: Round, value_id: &` |
| `driver/driver.rs -268,7+695,7` | [port, T13] | eeb7379f08d919eb40f8e195 | `pub fn polka_certificate( &self, round: Round, value_id: &` → `pub fn polka_certificate(&self, round: Round, value_id: &V` |
| `driver/driver.rs -277,3+704,4` | [port, T9, T13, T15] | 534f97ff876d712b179f55ef | `pub fn pending_inputs(&self) -> &[(Round, RoundInput<Ctx>)` → `pub fn pending_inputs(&self) -> (r: &Vec<(Round, RoundInpu` |
| `driver/driver.rs -282,3+710,3` | [port, T13] | c6a2f244241e8da98fb3cf8b | `pub fn last_prevote(&self) -> Option<&Ctx::Vote> { self.la` → `pub fn last_prevote(&self) -> (r: Option<&Vote<Ctx>>) ensu` |
| `driver/driver.rs -287,3+715,3` | [port, T13] | 6019e68ed7935fb1b6f80e37 | `pub fn last_precommit(&self) -> Option<&Ctx::Vote> { self.` → `pub fn last_precommit(&self) -> (r: Option<&Vote<Ctx>>) en` |
| `driver/driver.rs -292,3+720,3` | [port, T13] | bf9f4059051d1cd7c72385a2 | `pub fn round_certificate(&self) -> Option<&EnterRoundCerti` → `pub fn round_certificate(&self) -> (r: Option<&EnterRoundC` |
| `driver/driver.rs -297,8+725,4` | [port, T13] | ad3c8e4a29188b56f58b397c | `pub fn proposal_and_validity_for_round_and_value( &self, r` → `pub fn proposal_and_validity_for_round_and_value(&self, ro` |
| `driver/driver.rs -307,8+731,8` | [port, T13] | bd040011fd8b543e73342b65 | `pub fn valid_proposal_for_round_and_value( &self, round: R` → `pub fn valid_proposal_for_round_and_value(&self, round: Ro` |
| `driver/driver.rs -323,7+747,5` | [port, T9, T13, T15] | 4d0043874c92bfdccd68f736 | `pub fn proposals_and_validities_for_round( &self, round: R` → `pub fn proposals_and_validities_for_round(&self, round: Ro` |
| `driver/driver.rs -332,2+754,9` | [port, T11, T13, T15] | f1bdafcf6ac41d32edf4211d | `fn set_last_vote_cast(&mut self, vote: &Ctx::Vote) { asser` → `fn set_last_vote_cast(&mut self, vote: &Vote<Ctx>) require` |
| `driver/driver.rs -344,4+773,44` | [port, T4, T8, T9, T13, T15] | 27a8efc9191b4284641d3702 | `pub fn process(&mut self, msg: Input<Ctx>) -> Result<Vec<O` → `pub fn process(&mut self, msg: Input<Ctx>) -> (r: Result<V` |
| `driver/driver.rs -350,1+819,4` | [port, T4, T8, T9, T13] | 6652ed066e43ba63022c6d3d | `let mut outputs = vec![];` → `let mut outputs: Vec<Output<Ctx>> = Vec::new(); let ghost ` |
| `driver/driver.rs -353,0+825,2` | [port, T4, T8, T9, T13] | 5ee64000948d35b12e74f5b4 | ∅ → `let ghost d1 = *self; assert(remembers::<Ctx>(d0, outputs@` |
| `driver/driver.rs -354,0+828,5` | [port, T4, T8, T9, T13] | 3f2ea04922edf8ac985004cf | ∅ → `proof { lemma_lifted::<Ctx>(d1, *self, d0, m, more); lemma` |
| `driver/driver.rs -356,5+835,45` | [port, T4, T8, T9, T13] | 3f3f8ac5d661ba1081ae37dd | `while !self.pending_inputs.is_empty() { let new_pending = ` → `while !(self.pending_inputs.len() == 0) invariant h == d0.` |
| `driver/driver.rs -362,0+881,39` | [port, T4, T8, T9, T13] | afc9861ef1a958e1926f8b1a | ∅ → `let fed_output = self.apply_input(round, input, Ghost(fals` |
| `driver/driver.rs -363,0+921,13` | [port, T4, T8, T9, T13] | e22514bbb61706a020de1e42 | ∅ → `proof { assert(np.skip(np.len() as int) =~= Seq::empty());` |
| `driver/driver.rs -369,1+940,10` | [port, T13] | dcb58e303445818c93d5b90e | `fn lift_output(&mut self, round_output: RoundOutput<Ctx>, ` → `fn lift_output(&mut self, round_output: RoundOutput<Ctx>, ` |
| `driver/driver.rs -371,1+951,1` | [port, T15] | 29c134175b8af31e69e79d56 | `RoundOutput::NewRound(round) => outputs.push(Output::NewRo` → `RoundOutput::NewRound(round) => { outputs.push(Output::New` |
| `driver/driver.rs -373,1+953,1` | [port, T15] | d29fc7c0c29180fba54e78ae | `RoundOutput::Proposal(proposal) => outputs.push(Output::Pr` → `RoundOutput::Proposal(proposal) => { outputs.push(Output::` |
| `driver/driver.rs -375,1+955,1` | [port, T15] | 6e5c6607c1039185cf027969 | `RoundOutput::Vote(vote) => self.lift_vote_output(vote, out` → `RoundOutput::Vote(vote) => { self.lift_vote_output(vote, o` |
| `driver/driver.rs -377,1+957,1` | [port, T15] | 9bd36b61aed9366ee64116df | `RoundOutput::ScheduleTimeout(timeout) => outputs.push(Outp` → `RoundOutput::ScheduleTimeout(timeout) => { outputs.push(Ou` |
| `driver/driver.rs -384,1+964,6` | [port, T13] | dc134e470b18258ae612f794 | `RoundOutput::Decision(round, proposal) => outputs.push(Out` → `RoundOutput::Decision(round, proposal) => { outputs.push(O` |
| `driver/driver.rs -388,2+973,12` | [port, T1, T8, T13, T15] | 5bbfa6c51265123c3ad0e7cc | `fn lift_vote_output(&mut self, vote: Ctx::Vote, outputs: &` → `fn lift_vote_output(&mut self, vote: Vote<Ctx>, outputs: &` |
| `driver/driver.rs -400,3+995,4` | [port, T1, T8] | 40883a8b4d39e5865057a549 | `VoteType::Prevote => self.last_prevote.as_ref().is_none_or` → `VoteType::Prevote => match self.last_prevote.as_ref() { No` |
| `driver/driver.rs -404,10+1000,14` | [port, T1, T8] | 8d497fd19cbffee845eed27d | `let good_precommit = self.last_precommit.as_ref().is_none_` → `let good_precommit = match self.last_precommit.as_ref() { ` |
| `driver/driver.rs -425,1+1025,4` | [port, T13] | a26e2b682a9bfbff12072464 | `fn apply(&mut self, input: Input<Ctx>) -> Result<Option<Ro` → `fn apply(&mut self, input: Input<Ctx>) -> (r: Result<Optio` |
| `driver/driver.rs -429,3+1032,1` | [port, T15] | aa2839ef97978b5802758ac4 | `Input::NewRound(height, round, proposer) => { self.apply_n` → `Input::NewRound(height, round, proposer) => self.apply_new` |
| `driver/driver.rs -440,9+1041,7` | [port, T1, T13, T15] | eccc09bf81fea79d09806e5a | `fn apply_commit_certificate( &mut self, certificate: Exten` → `fn apply_commit_certificate(&mut self, certificate: Extend` |
| `driver/driver.rs -452,0+1051,8` | [port, T1, T13, T15] | e3bc2c1ac1bd0e7c0f38733a | ∅ → `let ghost d0 = *self; let ghost cert = certificate; let gh` |
| `driver/driver.rs -457,1+1064,1` | [port, T1] | df8fd857449448dde5d4801d | `if round > self.round() {` → `if self.round().lt(&round) {` |
| `driver/driver.rs -459,0+1066,24` | [port, T1, T13, T15] | 8a807d846c2a586d8b28e1a7 | ∅ → `proof { lemma_commit_votes::<Ctx>(cert); lemma_certificate` |
| `driver/driver.rs -461,13+1092,6` | [port, T1, T13, T15] | ee8fb6d9ed91321dc23d0f08 | `let round_input = self.store_and_multiplex_commit_certific` → `let ghost d0 = *self; let ghost cert = certificate; let gh` |
| `driver/driver.rs -475,0+1099,1` | [port, T1, T13] | 8515a83b13d10bc68bff218a | ∅ → `let ghost dh = *self;` |
| `driver/driver.rs -478,1+1103,1` | [port, T1] | 39f2dc6eb29091055396d744 | `if certificate.round > self.round() {` → `if self.round().lt(&certificate.round) {` |
| `driver/driver.rs -480,0+1105,4` | [port, T1, T13] | fad1c015e4490586b527c3a2 | ∅ → `proof { lemma_polka_votes::<Ctx>(cert); lemma_certificate_` |
| `driver/driver.rs -481,0+1110,2` | [port, T1, T13] | 073875d0e746ca6fc2c76fad | ∅ → `let ghost dr = *self; proof { assert(dr.me() == dh.me() &&` |
| `driver/driver.rs -482,3+1113,14` | [port, T1, T13] | 3c467f97dfb25cb8d59bccef | `match self.store_and_multiplex_polka_certificate(certifica` → `let picked = self.store_and_multiplex_polka_certificate(ce` |
| `driver/driver.rs -488,7+1130,8` | [port, T1, T13, T15] | 6f49d2a0f5d65566e372e4c9 | `fn apply_new_round( &mut self, height: Ctx::Height, round:` → `fn apply_new_round(&mut self, height: Ctx::Height, round: ` |
| `driver/driver.rs -504,1+1147,31` | [port, T1, T13, T15] | af7eedd821cc2e4c778931bc | `self.apply_input(round, RoundInput::NewRound(round))` → `let ghost dm = *self; let ghost d = (round, RoundInput::<C` |
| `driver/driver.rs -507,6+1180,10` | [port, T13] | c07afba314e67f2a8ad87769 | `fn apply_propose_value( &mut self, round: Round, value: Ct` → `fn apply_propose_value(&mut self, round: Round, value: Ctx` |
| `driver/driver.rs -515,10+1192,7` | [port, T1, T13, T15] | 405d40d6fe364883640b6926 | `fn apply_proposal( &mut self, proposal: SignedProposal<Ctx` → `fn apply_proposal(&mut self, proposal: SignedProposal<Ctx>` |
| `driver/driver.rs -527,1+1201,6` | [port, T1, T13] | c5840f0b095241be16c5f545 | `let round = proposal.round();` → `let round = proposal.message.round(); let ghost d0 = *self` |
| `driver/driver.rs -529,3+1208,16` | [port, T1, T13] | db17d11ba3a61b0e30fd53cf | `match self.store_and_multiplex_proposal(proposal, validity` → `let picked = self.store_and_multiplex_proposal(proposal, v` |
| `driver/driver.rs -535,9+1227,8` | [port, T1, T8, T13, T15] | 45878b9fdfee5446bd0d1604 | `fn apply_vote( &mut self, vote: SignedVote<Ctx>, ) -> Resu` → `fn apply_vote(&mut self, vote: SignedVote<Ctx>) -> (r: Res` |
| `driver/driver.rs -546,6+1237,4` | [port, T1, T8, T13] | 8e234248ca794735a6233f18 | `if self .validator_set .get_by_address(vote.validator_addr` → `proof { lemma_vote_ready::<Ctx>(*self, vote); lemma_vote_s` |
| `driver/driver.rs -554,1+1243,3` | [port, T1, T8, T13] | 41f1f983b4acd555c94d1052 | `let vote_round = vote.round();` → `assert(listed::<Ctx>(*self, vote.message.validator_address` |
| `driver/driver.rs -556,0+1247,8` | [port, T1, T8, T13, T15] | aaae273b307e4a36e45a3a5f | ∅ → `let ghost d0 = *self; let ghost v = vote; let ghost msg = ` |
| `driver/driver.rs -557,2+1256,9` | [port, T1, T8, T13] | ec98867d950fddb16c1acad0 | `let Some(output) = self.vote_keeper.apply_vote(vote, this_` → `let kept_output = self.vote_keeper.apply_vote(vote, this_r` |
| `driver/driver.rs -568,1+1274,1` | [port, T1, T8] | ca5459c3b7c88912c9f73dea | `self.store_precommit_any_round_certificate(vote_round)` → `self.store_precommit_any_round_certificate(vote_round);` |
| `driver/driver.rs -576,2+1282,2` | [port, T1, T8] | 316c47b46ca50b0182a7cd80 | `VKOutput::PrecommitValue(_) if vote_round > this_round => ` → `VKOutput::PrecommitValue(_) if this_round.lt(&vote_round) ` |
| `driver/driver.rs -580,0+1286,8` | [port, T1, T8, T13] | 764efe680dbea87d8224a6f4 | ∅ → `} let ghost dm = *self; let ghost o = output; proof { asse` |
| `driver/driver.rs -584,1+1298,3` | [port, T1, T8, T13] | be4cea620fa859c656502321 | `if round_input == RoundInput::NoInput {` → `if matches!(round_input, RoundInput::NoInput) { proof { le` |
| `driver/driver.rs -588,1+1304,5` | [port, T1, T8, T13] | dcad90a92cdb35bdac96b1d0 | `self.apply_input(input_round, round_input)` → `let ghost d = (input_round, round_input); proof { lemma_vo` |
| `driver/driver.rs -591,4+1311,17` | [port, T1, T8, T9, T11, T13, T15] | feefa4b2c1b1fe1196e05928 | `fn store_precommit_any_round_certificate(&mut self, vote_r` → `fn store_precommit_any_round_certificate(&mut self, vote_r` |
| `driver/driver.rs -596,6+1329,18` | [port, T1, T8, T9, T11, T13] | 398b2270743eb026da36aa1d | `let precommits: Vec<SignedVote<Ctx>> = per_round .received` → `let received = per_round.received_votes(); let ghost p = i` |
| `driver/driver.rs -610,0+1355,15` | [port, T1, T8, T9, T11, T13] | 75d6dba85281afaa07c08a81 | ∅ → `proof { let c = self.me(); assert(c == old(self).me() && s` |
| `driver/driver.rs -612,4+1372,15` | [port, T1, T5, T8, T9, T11, T13, T15] | 61d353b037a06f3b6436f8fe | `fn store_skip_round_certificate(&mut self, vote_round: Rou` → `fn store_skip_round_certificate(&mut self, vote_round: Rou` |
| `driver/driver.rs -619,7+1390,36` | [port, T1, T5, T8, T9, T11, T13] | 18c7c45e3f6947c20a958520 | `let mut seen_addresses = BTreeSet::new(); let skip_votes: ` → `let mut seen_addresses: super::super::map::VecSet<Ctx::Add` |
| `driver/driver.rs -634,0+1434,11` | [port, T1, T5, T8, T9, T11, T13] | d5be61fc69d93b6daa52adfc | ∅ → `proof { let c = self.me(); assert(c == old(self).me() && s` |
| `driver/driver.rs -636,4+1447,5` | [port, T13] | e1d598b19c7c39b2ff3a8fef | `fn store_round_certificate_from_commit_certificate( &mut s` → `fn store_round_certificate_from_commit_certificate(&mut se` |
| `driver/driver.rs -648,0+1460,1` | [port, T13] | f6f0e893874c089322fdd032 | ∅ → `assert(self.round_certificate->Some_0.certificate.round_si` |
| `driver/driver.rs -650,16+1463,23` | [port, T1, T8, T9, T13, T15] | 1da31f8e6657145107abca9c | `fn store_round_certificate_from_polka_certificate( &mut se` → `fn store_round_certificate_from_polka_certificate(&mut sel` |
| `driver/driver.rs -669,1+1489,1` | [port, T1, T8, T9] | 2395f23dbe8e3f8bb1a96931 | `height: certificate.height,` → `height: certificate.height.clone(),` |
| `driver/driver.rs -684,1+1504,14` | [port, T8, T13, T15] | 7385d399b06785779932478f | `fn ensure_precommit_round_certificate(&mut self, round: Ro` → `fn ensure_precommit_round_certificate(&mut self, round: Ro` |
| `driver/driver.rs -686,4+1519,1` | [port, T8] | 83e8b31f835d37bec49f6f45 | `if self .vote_keeper .is_threshold_met(&round, VoteType::P` → `if self.vote_keeper.is_threshold_met(&round, VoteType::Pre` |
| `driver/driver.rs -697,1+1527,2` | [port, T8, T13] | 286777a484aa9431f99e9b1d | `self.round_certificate = Some(EnterRoundCertificate::from_` → `let ghost x = *cert; let e = EnterRoundCertificate::from_c` |
| `driver/driver.rs -701,1+1532,4` | [port, T8, T13] | 45d8b2e999547044192551bb | `));` → `); self.round_certificate = Some(e); assert(e.certificate.` |
| `driver/driver.rs -705,2+1539,8` | [port, T8, T13, T15] | ab90751a96caffbb71d4aebd | `fn apply_timeout(&mut self, timeout: Timeout) -> Result<Op` → `fn apply_timeout(&mut self, timeout: Timeout) -> (r: Resul` |
| `driver/driver.rs -712,2+1552,8` | [port, T8, T13] | aa7d2398a242898ebc3fe408 | `TimeoutKind::Rebroadcast => return Ok(None), TimeoutKind::` → `TimeoutKind::Rebroadcast => { proof { lemma_ignored::<Ctx>` |
| `driver/driver.rs -716,1+1562,11` | [port, T8, T13] | 0a50ba7315dec928515a5fe3 | `let output = self.apply_input(timeout.round, input)?;` → `let ghost d = (timeout.round, input); proof { lemma_host_i` |
| `driver/driver.rs -723,4+1579,4` | [port, T8] | fd36fac46676cf76eac36d7d | `let needs_refresh = self .round_certificate .as_ref() .is_` → `let needs_refresh = match self.round_certificate.as_ref() ` |
| `driver/driver.rs -733,0+1589,4` | [port, T8, T13] | 561b43c6a6a3f91db24aa03a | ∅ → `proof { assert(self.me() == d1.me() && self.st() == d1.st(` |
| `driver/driver.rs -741,4+1601,5` | [port, T1, T7, T8, T13, T15] | db2982f06c7123ffe92ef95d | `fn apply_decide_on_sync( &mut self, proposal: Ctx::Proposa` → `fn apply_decide_on_sync(&mut self, proposal: Proposal<Ctx>` |
| `driver/driver.rs -750,6+1611,4` | [port, T1, T7, T8] | 43ccc70aad3868f79173ab81 | `let certificate = self.commit_certificate(round, &value_id` → `let certificate = match self.commit_certificate(round, &va` |
| `driver/driver.rs -758,5+1617,2` | [port, T1, T7, T8, T13, T15] | 43e5bb4fd6722299a4022c71 | `debug_assert_eq!( certificate.height, self.height(), "Cert` → `assert(certificate.height == self.round_state.height);` |
| `driver/driver.rs -766,1+1622,7` | [port, T1, T7, T8, T13] | 863472e2f27687dc677c0087 | `self.apply_input(round, RoundInput::ProposalAndPrecommitVa` → `let ghost d0 = *self; let ghost msg = Input::<Ctx>::SyncDe` |
| `driver/driver.rs -770,6+1632,10` | [port, T8, T13, T15] | b3419cef4bfab2cfe4df3044 | `fn apply_input( &mut self, input_round: Round, input: Roun` → `fn apply_input(&mut self, input_round: Round, input: Round` |
| `driver/driver.rs -778,1+1644,8` | [port, T8, T13] | e3a7656c4c76523dadbed13c | `let proposer_address = self.get_proposer()?.address().clon` → `let proposer_address = match self.get_proposer() { Ok(prop` |
| `driver/driver.rs -780,1+1653,9` | [port, T8, T13] | dac264273c87a6a27caf03b8 | `let (previous_step, output) = self.with_round_state(∣ctx, ` → `let (previous_step, output) = self.with_round_state(∣ctx: ` |
| `driver/driver.rs -788,0+1669,1` | [port, T8, T13] | 09d7f945c30fb2a6543877d8 | ∅ → `assert(self.round_state.height == d0.round_state.height);` |
| `driver/driver.rs -793,0+1675,7` | [port, T8, T13] | 4c04244c1189bdc445967b58 | ∅ → `proof { if d0.held() && may::<Ctx>(d0, d, peer) { let d1 =` |
| `driver/driver.rs -804,5+1693,8` | [port, T4, T8, T9, T13, T15] | b5d3d8c4ab53553ddcbb7bd6 | `fn with_round_state<T>( &mut self, f: impl FnOnce(&Ctx, &C` → `fn with_round_state<T, F: FnOnce(&Ctx, &Ctx::Address, Roun` |
| `driver/driver.rs -813,6+1705,0` | [port, T14] | 2851db7b80694dbd3bb12d5f | `pub fn get_traces(&self) -> &[malachitebft_core_state_mach` → ∅ |
| `driver/driver.rs -821,15+1707,0` | [port, T7, T14] | 581e9dfff414fbbe443a864a | `impl<Ctx> fmt::Debug for Driver<Ctx> where Ctx: Context, {` → ∅ |
| `driver/driver.rs -837,3+1708,2` | [port, T13] | 546b2d98e9adf8864372acb3 | `mod driver_tests;` → `} // verus!` |
| `driver/error.rs -1,1+1,3` | [port, T15] | 65ac7c2656155bd3f100ba3f | `use derive_where::derive_where;` → `use vstd::prelude::*; use super::super::types::*;` |
| `driver/error.rs -3,1+5,1` | [port, T13] | 41cd603aea53ceb78b2e5483 | `use malachitebft_core_types::{Context, Round, Value};` → `verus! {` |
| `driver/error.rs -6,6+8,1` | [port, T15] | 1de392f373a979b6614fcbbc | `pub enum Error<Ctx> where Ctx: Context, {` → `pub enum Error<Ctx: Context> {` |
| `driver/error.rs -13,1+10,0` | [port, T15] | 1eb8347d49f3416e9a569ca3 | comments or attributes → ∅ |
| `driver/error.rs -17,1+13,0` | [port, T15] | f6b434ab1b3f647614b40066 | comments or attributes → ∅ |
| `driver/error.rs -21,1+16,0` | [port, T15] | 0ccb4ad8ec9077a0b1ae72c8 | comments or attributes → ∅ |
| `driver/error.rs -25,1+19,0` | [port, T15] | bbf5a1e79dfef53644c8930c | comments or attributes → ∅ |
| `driver/error.rs -34,3+27,0` | [port, T15] | b633a1bd93e3e49b4d497edf | `"Received vote for height {vote_height} different from con` → ∅ |
| `driver/error.rs -45,1+35,0` | [port, T15] | bffd0fc76b1e9e655f8a6e03 | comments or attributes → ∅ |
| `driver/error.rs -54,1+43,0` | [port, T15] | b2094b75496dce1fdef64fb6 | comments or attributes → ∅ |
| `driver/error.rs -59,1+47,1` | [port, T15] | 6f2d6c09ae86bc3491eb75a9 | `value_id: <Ctx::Value as Value>::Id,` → `value_id: ValueId<Ctx>,` |
| `driver/error.rs -62,0+50,2` | [port, T13] | 00c650378e9b2ebe342f9648 | ∅ → `} // verus!` |
| `driver/input.rs -1,4+1,3` | [port, T15] | 669e2c9ebf0ba384d6ca1513 | `use malachitebft_core_types::{ Context, ExtendedCommitCert` → `use vstd::prelude::*; use super::super::types::*;` |
| `driver/input.rs -6,1+5,1` | [port, T13] | b0247c09c5cb03d6a89863fb | `use derive_where::derive_where;` → `verus! {` |
| `driver/input.rs -8,6+7,2` | [port, T15] | b91c7fbfc006b9b24e8c71e7 | `pub enum Input<Ctx> where Ctx: Context, {` → `pub enum Input<Ctx: Context> {` |
| `driver/input.rs -38,1+33,1` | [port, T15] | 3a888fe2146453fa3ac7ca59 | `SyncDecision(Ctx::Proposal),` → `SyncDecision(Proposal<Ctx>),` |
| `driver/input.rs -40,0+35,2` | [port, T13] | 00c650378e9b2ebe342f9648 | ∅ → `} // verus!` |
| `driver/mux.rs -29,0+29,15` | [port, T15] | 9d4c3ceab70076dcede09387 | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `driver/mux.rs -30,1+45,1` | [port, T13] | a99e97948586138df58d9469 | `use alloc::vec::Vec;` → `verus! {` |
| `driver/mux.rs -32,17+47,1` | [port, T15] | e45c539cfa5f8668a99eea3f | `use malachitebft_core_state_machine::input::Input as Round` → `impl<Ctx: Context> Driver<Ctx> {` |
| `driver/mux.rs -85,5+84,5` | [port, T1, T8, T11, T13, T15] | 2f65460c7eeb5bca985cb889 | `pub(crate) fn multiplex_proposal( &mut self, proposal: Ctx` → `pub(crate) fn multiplex_proposal(&self, proposal: Proposal` |
| `driver/mux.rs -91,1+90,1` | [port, T1, T8, T11, T13] | 4d48207973dd1f42b22f5095 | `assert_eq!(self.height(), proposal.height());` → `assert(self.round_state.height == proposal.height);` |
| `driver/mux.rs -94,1+93,1` | [port, T1, T8, T11] | 6826a128a50fcb7eabe2d3e0 | `if self.round_state.round == Round::Nil {` → `if self.round_state.round.is_nil() {` |
| `driver/mux.rs -100,6+99,2` | [port, T1, T8, T11] | 561c5f2be65e956b13f204e4 | `&& proposal.pol_round() < self.round_state.round && self.v` → `&& proposal.pol_round().lt(&self.round_state.round) && sel` |
| `driver/mux.rs -129,9+124,2` | [port, T1, T8, T11] | e4cfdf2bc628f23b8f477c6e | `&& (self .vote_keeper .commit_certificate(proposal.round()` → `&& (self.vote_keeper.commit_certificate(proposal.round(), ` |
| `driver/mux.rs -150,5+138,1` | [port, T1, T8, T11] | 192bfd1076ab995d3ad8a629 | `let polka_for_current = self.vote_keeper.is_threshold_met(` → `let polka_for_current = self.vote_keeper.is_threshold_met(` |
| `driver/mux.rs -156,1+140,1` | [port, T1, T8, T11] | 5ea3608f92ce71ab50857d1f | `let polka_current = polka_for_current && self.round_state.` → `let polka_current = polka_for_current && step_ge(self.roun` |
| `driver/mux.rs -180,5+164,10` | [port, T11, T13, T15] | 37721d925cabb5f993b7118f | `pub(crate) fn store_and_multiplex_proposal( &mut self, sig` → `pub(crate) fn store_and_multiplex_proposal(&mut self, sign` |
| `driver/mux.rs -186,1+175,1` | [port, T11, T13] | d65965015648bc02a58ad40b | `assert_eq!(self.height(), signed_proposal.height());` → `assert(self.round_state.height == signed_proposal.message.` |
| `driver/mux.rs -189,0+178,1` | [port, T11, T13] | 8b7bac57a262104a11e7ebac | ∅ → `let ghost m = signed_proposal.message;` |
| `driver/mux.rs -191,7+181,1` | [port, T11] | f86221489b44090e16e2c3eb | `if let StoreProposalResult::Equivocation { existing, confl` → `if let StoreProposalResult::Equivocation { existing, confl` |
| `driver/mux.rs -199,0+183,13` | [port, T11, T13] | c3f8f54ef7e575aa0ccda316 | ∅ → `} proof { let pk0 = old(self).proposal_keeper; let pk1 = s` |
| `driver/mux.rs -214,1+211,10` | [port, T1, T2, T8, T13, T15] | 0d77e559ca12eef3ec8c9502 | `fn apply_commit_certificate_votes(&mut self, certificate: ` → `fn apply_commit_certificate_votes(&mut self, certificate: ` |
| `driver/mux.rs -216,16+222,30` | [port, T1, T2, T8, T13] | e333bce12abe52ee91771d30 | `for commit_signature in &certificate.commit_signatures { l` → `let ghost vk0 = self.vote_keeper; let ghost vs = certifica` |
| `driver/mux.rs -233,0+253,1` | [port, T1, T2, T8, T13] | b133371bf51196c5ad89cb08 | ∅ → `assert(vs.take(i as int) =~= vs);` |
| `driver/mux.rs -245,1+266,10` | [port, T1, T8, T13, T15] | d1cdb5fc5ac88d9915f82a20 | `fn apply_polka_certificate_votes(&mut self, certificate: &` → `fn apply_polka_certificate_votes(&mut self, certificate: &` |
| `driver/mux.rs -247,4+277,27` | [port, T1, T8, T13] | 0d669b69b1c0f4112f71024e | `for signed_vote in certificate.votes(&self.ctx) { let _ = ` → `let ghost vk0 = self.vote_keeper; let ghost vs = certifica` |
| `driver/mux.rs -252,0+305,1` | [port, T1, T8, T13] | 1a6aac46d9c7042ea2a94307 | ∅ → `assert(vs.take(i as int) =~= vs);` |
| `driver/mux.rs -254,4+308,12` | [port, T1, T11, T13, T15] | 9f5bb84915cc003c1edad165 | `pub(crate) fn store_and_multiplex_commit_certificate( &mut` → `pub(crate) fn store_and_multiplex_commit_certificate(&mut ` |
| `driver/mux.rs -259,1+321,1` | [port, T1, T11, T13] | 9880f95b43085923f23be0cc | `assert_eq!(self.height(), certificate.height);` → `assert(self.round_state.height == certificate.height);` |
| `driver/mux.rs -267,0+329,1` | [port, T1, T11, T13] | 999cfd75b16966249cf09c4a | ∅ → `let ghost k = self.vote_keeper;` |
| `driver/mux.rs -268,0+331,9` | [port, T1, T11, T13] | 2a5769f928eeecd95a6e42f5 | ∅ → `proof { let vk0 = old(self).vote_keeper; let k1 = self.vot` |
| `driver/mux.rs -270,3+342,1` | [port, T1, T11] | 6e01e6e440f4baf0c1407abd | `if let Some((signed_proposal, validity)) = self.proposal_a` → `if let Some((signed_proposal, validity)) = self.proposal_a` |
| `driver/mux.rs -279,1+349,1` | [port, T1, T11] | 27b64947c305c5e7dde1b9c9 | `if certificate_round > self.round() {` → `if self.round().lt(&certificate_round) {` |
| `driver/mux.rs -296,4+366,11` | [port, T1, T8, T11, T13, T15] | 562bb68c4079e996b4ab34c1 | `pub(crate) fn store_and_multiplex_polka_certificate( &mut ` → `pub(crate) fn store_and_multiplex_polka_certificate(&mut s` |
| `driver/mux.rs -301,1+378,1` | [port, T1, T8, T11, T13] | 764d48a9180d83d4118f3728 | `assert_eq!(self.height(), certificate.height);` → `assert(self.round_state.height == certificate.height);` |
| `driver/mux.rs -312,1+389,1` | [port, T1, T8, T11] | 9b4bf4ebaf42daadb1a937c7 | `if certificate_round > self.round() {` → `if self.round().lt(&certificate_round) {` |
| `driver/mux.rs -316,4+393,4` | [port, T1, T8, T11, T13] | 7c3d41a810e8e29a7bc8ba39 | `let Some((signed_proposal, validity)) = self .proposal_and` → `proof { lemma_place_id::<Ctx>(self.proposal_keeper.props(s` |
| `driver/mux.rs -324,1+401,1` | [port, T1, T8, T11] | f7e78af1a044b20002f12224 | `if certificate_value_id == proposal.value().id() {` → `if certificate_value_id.eq(&proposal.value().id()) {` |
| `driver/mux.rs -327,4+404,1` | [port, T1, T8, T11] | 7ce1f2dc11dda1a3602862f9 | `Some(( proposal.round(), RoundInput::ProposalAndPolkaPrevi` → `Some((proposal.round(), RoundInput::ProposalAndPolkaPrevio` |
| `driver/mux.rs -332,4+406,1` | [port, T1, T8, T11] | ebffcbcdf3e83c3562004f0a | `Some(( proposal.round(), RoundInput::ProposalAndPolkaCurre` → `Some((proposal.round(), RoundInput::ProposalAndPolkaCurren` |
| `driver/mux.rs -340,4+411,1` | [port, T1, T8, T11] | 2ca46c90b7eb8d1c3453d3bf | `Some(( proposal.round(), RoundInput::InvalidProposalAndPol` → `Some((proposal.round(), RoundInput::InvalidProposalAndPolk` |
| `driver/mux.rs -357,5+425,5` | [port, T1, T8, T13, T15] | 13959f0d4be3e8bd5fcbd7e5 | `pub(crate) fn multiplex_vote_threshold( &mut self, new_thr` → `pub(crate) fn multiplex_vote_threshold(&self, new_threshol` |
| `driver/mux.rs -368,7+436,3` | [port, T1, T8] | 1212f15c6c85d0452a1e3f69 | `if let Some(proposal) = self.valid_proposal_for_round_and_` → `if let Some(proposal) = self.valid_proposal_for_round_and_` |
| `driver/mux.rs -381,3+445,1` | [port, T1, T8] | 8b9d32f5c83d6c904cd68909 | `if let Some((proposal, validity)) = self.proposal_and_vali` → `if let Some((proposal, validity)) = self.proposal_and_vali` |
| `driver/mux.rs -427,2+489,9` | [port, T1, T8, T9, T13, T15] | 3efa02bf37e86d1d9a8f07b3 | `pub(crate) fn multiplex_step_change(&mut self, round: Roun` → `pub(crate) fn multiplex_step_change(&self, round: Round) -` |
| `driver/mux.rs -430,1+499,2` | [port, T1, T8, T9, T13] | 6642aa705c0edca4ad00d280 | `let proposals = self.proposals_and_validities_for_round(ro` → `let proposals = self.proposals_and_validities_for_round(ro` |
| `driver/mux.rs -432,1+502,9` | [port, T1, T8, T9, T13] | a0e8971dd2feba7c423a34e6 | `for (signed_proposal, validity) in proposals {` → `let mut i: usize = 0; while i < proposals.len() invariant ` |
| `driver/mux.rs -435,0+513,5` | [port, T1, T8, T9, T13] | 852598e0e973691082ea76dc | ∅ → `proof { assert(ps.take(i + 1).drop_last() =~= ps.take(i as` |
| `driver/mux.rs -438,1+521,1` | [port, T1, T8, T9] | 82033e058c1c1125faea6e9c | `if let Some(input) = self.multiplex_proposal(proposal.clon` → `if let Some(input) = self.multiplex_proposal(proposal.clon` |
| `driver/mux.rs -444,4+527,1` | [port, T1, T8, T9] | 0f9dcbcd4b93cb7f0e81945b | `.push(self.multiplex_vote_threshold( VKOutput::PolkaValue(` → `.push(self.multiplex_vote_threshold(VKOutput::PolkaValue(p` |
| `driver/mux.rs -451,0+531,1` | [port, T1, T8, T9] | 1f0cedf5a89aec0e98fc4601 | ∅ → `i += 1;` |
| `driver/mux.rs -452,0+533,1` | [port, T1, T8, T9, T13] | 822d2eb55719e800092be940 | ∅ → `assert(ps.take(i as int) =~= ps);` |
| `driver/mux.rs -453,2+535,18` | [port, T1, T8, T9, T13] | 3799d43d9e8c4c808b135569 | `for threshold in find_non_value_threshold(&self.vote_keepe` → `let thresholds = find_non_value_threshold(&self.vote_keepe` |
| `driver/mux.rs -456,0+554,1` | [port, T1, T8, T9, T13] | 8b8353a62b6438133c0ed32f | ∅ → `assert(b.take(j as int) =~= b);` |
| `driver/mux.rs -461,6+560,4` | [port, T13] | 551cb50dca20013be2487898 | `fn find_non_value_threshold<Ctx>( votekeeper: &VoteKeeper<` → `proof fn lemma_poured_step<Ctx: Context>(vk0: VoteKeeper<C` |
| `driver/mux.rs -468,1+565,66` | [port, T8, T9, T13, T15] | 51c16c6238d5f096274daf21 | `let mut outputs = Vec::new();` → `let v = vs[i]; let t1 = vs.take(i + 1); assert(t1.drop_las` |
| `driver/mux.rs -470,1+632,2` | [port, T8, T9, T13] | 5bbfe5089f425789c00e0053 | `outputs.push(VKOutput::PolkaNil)` → `outputs.push(VKOutput::PolkaNil); assert(outputs@ =~= seq!` |
| `driver/mux.rs -472,1+635,2` | [port, T8, T9, T13] | bfd3b697bf965b20f565f284 | `outputs.push(VKOutput::PolkaAny)` → `outputs.push(VKOutput::PolkaAny); assert(outputs@ =~= seq!` |
| `driver/mux.rs -474,0+638,1` | [port, T8, T9, T13] | cf3ee0866df6fd4556a1adc9 | ∅ → `assert(!reached::<Ctx>(*votekeeper, round, VoteType::Prevo` |
| `driver/mux.rs -481,14+646,4` | [port, T13] | 6c5153c80bd3f3d3af37694d | `fn has_polka_value<Ctx>( votekeeper: &VoteKeeper<Ctx>, rou` → `fn has_polka_value<Ctx: Context>(votekeeper: &VoteKeeper<C` |
| `driver/mux.rs -497,6+652,4` | [port, T13] | dee955bf392cf01a78802c71 | `fn has_polka_nil<Ctx>(votekeeper: &VoteKeeper<Ctx>, round:` → `fn has_polka_nil<Ctx: Context>(votekeeper: &VoteKeeper<Ctx` |
| `driver/mux.rs -505,6+658,4` | [port, T13] | 7581f644d882ce1c81edf2f6 | `fn has_polka_any<Ctx>(votekeeper: &VoteKeeper<Ctx>, round:` → `fn has_polka_any<Ctx: Context>(votekeeper: &VoteKeeper<Ctx` |
| `driver/mux.rs -513,6+664,6` | [port, T13] | dd856a907e9e149d4e0052ef | `fn has_precommit_any<Ctx>(votekeeper: &VoteKeeper<Ctx>, ro` → `fn has_precommit_any<Ctx: Context>(votekeeper: &VoteKeeper` |
| `driver/output.rs -1,1+1,5` | [port, T15] | bf20bdc023af7a86e6a09ea7 | `use derive_where::derive_where;` → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `driver/output.rs -3,1+7,1` | [port, T13] | bb3fc97d26af47b5ebf9da26 | `use malachitebft_core_types::{Context, Round, Timeout};` → `verus! {` |
| `driver/output.rs -5,6+9,2` | [port, T15] | 42c5f7151eb156a245b5a40d | `pub enum Output<Ctx> where Ctx: Context, {` → `pub enum Output<Ctx: Context> {` |
| `driver/output.rs -15,1+15,1` | [port, T15] | ea2122a096d0349f0b8ab662 | `Propose(Ctx::Proposal),` → `Propose(Proposal<Ctx>),` |
| `driver/output.rs -18,1+18,1` | [port, T15] | 4ffad1fcfee5bf8d254d73e8 | `Vote(Ctx::Vote),` → `Vote(Vote<Ctx>),` |
| `driver/output.rs -21,1+21,1` | [port, T15] | 57f0019fc0710f936d17338c | `Decide(Round, Ctx::Proposal),` → `Decide(Round, Proposal<Ctx>),` |
| `driver/output.rs -30,0+30,87` | [port, T13, T15] | 34cc1edeb2caa9e0668ff96a | ∅ → `pub open spec fn round_of(r: int) -> Round { if r < 0 { Ro` |
| `driver/proposal_keeper.rs -2,0+2,4` | [port, T15] | 46d3669adb5c332f5581024a | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `driver/proposal_keeper.rs -3,11+7,1` | [port, T5, T13] | 189316275f42f733f26f1567 | `use alloc::collections::BTreeMap; use alloc::vec; use allo` → `verus! {` |
| `driver/proposal_keeper.rs -20,2+14,0` | [port, T15] | 445692786e629934297ac148 | comments or attributes → ∅ |
| `driver/proposal_keeper.rs -35,5+27,6` | [port, T13, T15] | fe9031667ff2d5bff10c6ab0 | `pub struct PerRound<Ctx> where Ctx: Context,` → `pub type Props<Ctx> = Seq<(SignedProposal<Ctx>, Validity)>` |
| `driver/proposal_keeper.rs -41,2+34,4` | [port, T15] | 0baad3e15d7c11be1ce72b2c | `proposals: Vec<(SignedProposal<Ctx>, Validity)>,` → `if ps.len() == 0 { -1 } else { let i = place::<Ctx>(ps.dro` |
| `driver/proposal_keeper.rs -45,3+40,3` | [port, T13, T15] | 1cce517d1579f73d98ad637d | `impl<Ctx> PerRound<Ctx> where Ctx: Context,` → `pub open spec fn place_id<Ctx: Context>(ps: Props<Ctx>, id` |
| `driver/proposal_keeper.rs -49,8+44,78` | [port, T9, T13, T15] | 444b8800519e586bf5c68d94 | `fn get_first_proposal_and_validity( &self, value_id: Value` → `if ps.len() == 0 { -1 } else { let i = place_id::<Ctx>(ps.` |
| `driver/proposal_keeper.rs -59,3+124,21` | [port, T1, T8, T9, T13, T15] | 274b99596b0c5e8a295c7674 | `fn get_first_proposal(&self) -> Option<&SignedProposal<Ctx` → `fn get_first_proposal_and_validity(&self, value_id: ValueI` |
| `driver/proposal_keeper.rs -64,0+147,6` | [port, T8, T13, T15] | eef5071e109adc41122c78af | ∅ → `fn get_first_proposal(&self) -> (r: Option<&SignedProposal` |
| `driver/proposal_keeper.rs -65,3+154,4` | [port, T9, T13, T15] | d13b776d16296b02feda7f3a | `pub fn get_proposals_and_validities(&self) -> &[(SignedPro` → `pub fn get_proposals_and_validities(&self) -> (r: &Vec<(Si` |
| `driver/proposal_keeper.rs -79,5+169,6` | [port, T6, T13] | 45d78f78a3ab73a839844181 | `pub fn add( &mut self, proposal: SignedProposal<Ctx>, vali` → `pub fn add(&mut self, proposal: SignedProposal<Ctx>, valid` |
| `driver/proposal_keeper.rs -93,3+184,12` | [port, T6, T13, T15] | 7aeda808d116ae0a4d268820 | `match self.proposal_validity_mut(&proposal) { Some(existin` → `match self.proposal_place(&proposal) { Some(i) => { let ex` |
| `driver/proposal_keeper.rs -106,8+206,17` | [port, T8, T9, T13, T15] | be00d245abe85220bf1d9358 | `fn contains_message_with_validity( &self, proposal: &Signe` → `fn contains_message_with_validity(&self, proposal: &Signed` |
| `driver/proposal_keeper.rs -116,1+225,5` | [port, T8, T11, T13, T15] | 45c4e4b77fd9aefa3f11229e | `fn verify_same_validator(&self, proposal: &SignedProposal<` → `fn verify_same_validator(&self, proposal: &SignedProposal<` |
| `driver/proposal_keeper.rs -118,8+231,1` | [port, T8, T11, T13] | a97b6efd317b2c51ac7a6508 | `assert_eq!( first.validator_address(), proposal.validator_` → `assert(first.message.validator_address == proposal.message` |
| `driver/proposal_keeper.rs -129,5+235,17` | [port, T6, T13, T15] | 455f946a0d6923f984e9325f | `fn proposal_validity_mut(&mut self, proposal: &SignedPropo` → `fn proposal_place(&self, proposal: &SignedProposal<Ctx>) -` |
| `driver/proposal_keeper.rs -136,25+254,11` | [port, T6, T9, T13, T15] | d65d05a3617515f140e6aee5 | `fn update_validity(proposal: &SignedProposal<Ctx>, current` → `fn update_validity(proposal: &SignedProposal<Ctx>, current` |
| `driver/proposal_keeper.rs -164,1+268,4` | [port, T11, T13, T15] [fix F2] | ab8a5d5ef039a147f4dda7a2 | `fn check_equivocation(&self, proposal: SignedProposal<Ctx>` → `fn check_equivocation(&self, proposal: SignedProposal<Ctx>` |
| `driver/proposal_keeper.rs -166,4+273,1` | [port, T11] [fix F2] | f902707b18870f496f3453a2 | `let existing = self .get_first_proposal() .expect("at leas` → `let existing = self.get_first_proposal().unwrap().clone();` |
| `driver/proposal_keeper.rs -171,4+275,4` | [port, T11, T15] [fix F2] | faf7b99d80368a64f05521ee | `StoreProposalResult::Equivocation { existing, conflicting:` → `if existing.message.eq(&proposal.message) { return StorePr` |
| `driver/proposal_keeper.rs -182,5+286,1` | [port, T15] | b3e32d91d2c1c63dd1807c82 | `pub struct ProposalKeeper<Ctx> where Ctx: Context, {` → `pub struct ProposalKeeper<Ctx: Context> {` |
| `driver/proposal_keeper.rs -188,1+288,1` | [port, T5, T15] | f2a5e8aa59b08c6d2fe301da | `per_round: BTreeMap<Round, PerRound<Ctx>>,` → `pub per_round: VecMap<Round, PerRound<Ctx>>,` |
| `driver/proposal_keeper.rs -191,1+291,1` | [port, T15] | a83b7cfba91a09b9c1f7839d | `evidence: EvidenceMap<Ctx>,` → `pub evidence: EvidenceMap<Ctx>,` |
| `driver/proposal_keeper.rs -194,7+294,6` | [port, T13, T15] | 80631d0f13c1ed80f18eacb5 | `impl<Ctx> ProposalKeeper<Ctx> where Ctx: Context, { pub fn` → `impl<Ctx: Context> ProposalKeeper<Ctx> { pub open spec fn ` |
| `driver/proposal_keeper.rs -203,0+302,8` | [port, T5, T9, T13, T15] | 709478d8c547d7db12459d93 | ∅ → `pub fn new() -> (r: Self) ensures r.wf(), forall∣q: Round∣` |
| `driver/proposal_keeper.rs -204,8+311,12` | [port, T8, T13, T15] | fb5a09d6f9c161877b919d57 | `pub fn get_proposal_and_validity_for_round_and_value( &sel` → `pub fn get_proposal_and_validity_for_round_and_value(&self` |
| `driver/proposal_keeper.rs -215,13+326,24` | [port, T5, T8, T9, T13, T14, T15] | 4308cee94c825f99fdf538ac | `pub fn get_proposals_and_validities_for_round( &self, roun` → `pub fn get_proposals_and_validities_for_round(&self, round`. Omit all_rounds, an external map reader |
| `driver/proposal_keeper.rs -231,3+353,1` | [port, T13] | 57550e9fb720d85f499c80df | `pub fn evidence(&self) -> &EvidenceMap<Ctx> { &self.eviden` → `pub fn evidence(&self) -> (r: &EvidenceMap<Ctx>) ensures *` |
| `driver/proposal_keeper.rs -236,3+356,5` | [port, T4, T13, T15] | dc144e2c624a88c5d80203e0 | `pub fn take_evidence(&mut self) -> EvidenceMap<Ctx> { core` → `pub fn take_evidence(&mut self) -> (r: EvidenceMap<Ctx>) r` |
| `driver/proposal_keeper.rs -244,9+366,20` | [port, T6, T8, T9, T13, T15] | 3c1369374727a5d48e984129 | `pub fn store_proposal( &mut self, proposal: SignedProposal` → `pub fn store_proposal(&mut self, proposal: SignedProposal<` |
| `driver/proposal_keeper.rs -265,23+398,7` | [port, T12, T13, T15] | 9e6b71e164c5353c0cfd8b04 | `pub fn record_evidence( &mut self, existing: SignedProposa` → `pub fn record_evidence(&mut self, existing: SignedProposal` |
| `driver/proposal_keeper.rs -291,6+408,2` | [port, T5, T15] | f43e35a6fad3dbabccafaa48 | `pub struct EvidenceMap<Ctx> where Ctx: Context, { map: BTr` → `pub struct EvidenceMap<Ctx: Context> { pub map: VecMap<Ctx` |
| `driver/proposal_keeper.rs -299,7+412,24` | [port, T13, T15] | 401d98db7a8ee1855dbb4bb4 | `impl<Ctx> EvidenceMap<Ctx> where Ctx: Context, { pub fn ne` → `pub open spec fn proposed_twice<Ctx: Context>(p: DoublePro` |
| `driver/proposal_keeper.rs -308,3+438,5` | [port, T13, T15] | 472758cc5a468ed4efeaba1c | `pub fn is_empty(&self) -> bool { self.map.is_empty()` → `pub open spec fn wf(&self) -> bool { &&& self.map.wf() &&&` |
| `driver/proposal_keeper.rs -313,3+445,22` | [port, T13, T15] | b2cc8a3276737b77e7156a75 | `pub fn get(&self, address: &Ctx::Address) -> Option<&Vec<D` → `pub open spec fn accused(&self) -> Seq<Ctx::Address> { sel` |
| `driver/proposal_keeper.rs -318,0+469,18` | [port, T5, T9, T13, T15] | 094bd11d52f6f3d201653b3e | ∅ → `pub fn new() -> (r: Self) ensures r.wf(), forall∣a: Ctx::A` |
| `driver/proposal_keeper.rs -319,1+488,1` | [port, T1, T6, T7, T8, T9, T15] | f0c59439482b93551e3be94d | comments or attributes → comments or attributes |
| `driver/proposal_keeper.rs -327,8+496,31` | [port, T1, T6, T7, T8, T9, T13, T15] | 488e2a98e194b32a285456b1 | `pub fn add(&mut self, existing: SignedProposal<Ctx>, confl` → `pub fn add(&mut self, existing: SignedProposal<Ctx>, confl` |
| `driver/proposal_keeper.rs -336,9+528,20` | [port, T1, T6, T7, T8, T9, T13] | b639073f34aa01f9a4a0fc7e | `if let Some(evidence) = self.map.get_mut(conflicting.valid` → `let address = conflicting.message.validator_address().clon` |
| `driver/proposal_keeper.rs -346,7+549,8` | [port, T1, T6, T7, T8, T9, T13] | 75c8c241d7728cbaee0665ed | `evidence.push((existing, conflicting)); } else { self.map.` → `assert(self.map.spec_get(a0) is Some); assert forall∣a: Ct` |
| `driver/proposal_keeper.rs -354,2+558,1` | [port, T1, T6, T7, T8, T9] | def24fcd51ae7c215bd26a67 | `true` → `r` |
| `driver/proposal_keeper.rs -359,10+562,4` | [port, T5, T13, T14, T15] | dd6eb32de9b71f0ef29378de | `pub fn len(&self) -> usize { self.map.len() } pub fn iter(` → `pub fn len(&self) -> (r: usize) ensures r == self.accused(`. Omit the external iter reader. Keep len |
| `driver/proposal_keeper.rs -371,27+568,1` | [port, T13, T14] | b4b10d7e857edf9809ee0213 | `impl<'a, Ctx> IntoIterator for &'a EvidenceMap<Ctx> where ` → `} // verus!`. Both owned and borrowed IntoIterator implementations and their associated types are omitted. No contracted caller consumes or iterates the map |
| `votekeeper/count.rs -2,0+2,6` | [port, T15] | c68593433519b32ab47fb7d1 | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `votekeeper/count.rs -3,7+9,1` | [port, T5, T13] | 2c645cb1a6104609b0bf364d | `use alloc::collections::BTreeSet; use derive_where::derive` → `verus! {` |
| `votekeeper/count.rs -12,1+12,0` | [port, T15] | 1cc411b171d15ee076d09042 | comments or attributes → ∅ |
| `votekeeper/count.rs -14,1+13,0` | [port, T15] | a86497d6653c12f9bf5cd0ae | comments or attributes → ∅ |
| `votekeeper/count.rs -18,0+16,3` | [port, T15] | 05c2464ef7b9bae0c103f9b2 | ∅ → `pub validator_addresses: VecSet<Ctx::Address>, }` |
| `votekeeper/count.rs -19,2+20,44` | [port, T5, T13, T15] | bd95d31deb2922d2ed0cb27f | `pub validator_addresses: BTreeSet<Ctx::Address>,` → `pub open spec fn count_ok<Ctx: Context>(c: VoteCount<Ctx>,` |
| `votekeeper/count.rs -24,5+67,13` | [port, T5, T13, T15] | f889e8577c8d6ae70949bfd5 | `pub fn new() -> Self { VoteCount { values_weights: ValuesW` → `pub fn new() -> (r: Self) ensures forall∣vals: Seq<(Ctx::A` |
| `votekeeper/count.rs -30,0+81,1` | [port, T5] | 7bc05e65049b7766f8bcfbee | ∅ → `r` |
| `votekeeper/count.rs -32,3+84,25` | [port, T13, T15] | 504f1f548f5db760b60fcdbc | `pub fn add(&mut self, vote: &Ctx::Vote, weight: Weight) ->` → `pub fn add(&mut self, vote: &Vote<Ctx>, weight: VotingPowe` |
| `votekeeper/count.rs -39,3+113,14` | [port, T13] | 1caf82bcb511853ef85bdf85 | `self.validator_addresses .insert(vote.validator_address().` → `self.validator_addresses.insert(vote.validator_address().c` |
| `votekeeper/count.rs -45,8+130,34` | [port, T13, T15] | d9c1ed02ddc7a35c16dc7536 | `pub fn replace( &mut self, old_value: &NilOrVal<ValueId<Ct` → `pub fn replace(&mut self, old_value: &NilOrVal<ValueId<Ctx` |
| `votekeeper/count.rs -55,0+166,15` | [port, T13] | f7903f0b642e7d32773770aa | ∅ → `proof { assert forall∣id: NilOrVal<ValueId<Ctx>>∣ #[trigge` |
| `votekeeper/count.rs -58,3+184,4` | [port, T13] | 6c54ead6d40a3f36031047e7 | `pub fn get(&self, value: &NilOrVal<ValueId<Ctx>>) -> Weigh` → `pub fn get(&self, value: &NilOrVal<ValueId<Ctx>>) -> (r: V` |
| `votekeeper/count.rs -62,4+189,5` | [port, T13, T15] | 3769ca5c77c69b9c0aa1da20 | `pub fn sum(&self) -> Weight { self.values_weights.sum() }` → `pub fn sum(&self) -> (r: VotingPower) requires weight_sum(` |
| `votekeeper/count.rs -68,6+196,9` | [port, T13] | 5cc3b313de2a79a9f2960773 | `pub fn is_threshold_met( &self, threshold: Threshold<Value` → `pub fn is_threshold_met(&self, threshold: Threshold<ValueI` |
| `votekeeper/count.rs -95,4+226,1` | [port, T13] | 0ec6c9b17304a1b887be1359 | `mod tests;` → `} // verus!` |
| `votekeeper/evidence.rs -2,0+2,3` | [port, T15] | e27d64118e69949b66347207 | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `votekeeper/evidence.rs -3,2+6,1` | [port, T5, T13] | a588d1cdac2120e1462b16a2 | `use alloc::collections::btree_map::BTreeMap; use alloc::{v` → `verus! {` |
| `votekeeper/evidence.rs -6,8+8,1` | [port, T15] | 6dbb5cb11905c0f7b79bfb2c | `use derive_where::derive_where; use malachitebft_core_type` → comments or attributes |
| `votekeeper/evidence.rs -17,6+12,2` | [port, T5, T15] | 560c14b50ed5e7ff7e4e1987 | `pub struct EvidenceMap<Ctx> where Ctx: Context, { map: BTr` → `pub struct EvidenceMap<Ctx: Context> { pub map: VecMap<Ctx` |
| `votekeeper/evidence.rs -25,3+16,11` | [port, T1, T13, T15] | 286f89b6f4074d184cb0593d | `impl<Ctx> EvidenceMap<Ctx> where Ctx: Context,` → `pub open spec fn same_vote<Ctx: Context>(x: SignedVote<Ctx` |
| `votekeeper/evidence.rs -29,3+28,30` | [port, T1, T13, T15] | 0402e51e83cb72c22ef00e5e | `pub fn new() -> Self { Self::default()` → `let (a, b) = (&x.message, &y.message); a.typ == b.typ && a` |
| `votekeeper/evidence.rs -34,3+60,7` | [port, T13, T15] | 4925732004df022c91185a7c | `pub fn is_empty(&self) -> bool { self.map.is_empty()` → `pub open spec fn wf(&self) -> bool { &&& self.map.wf() &&&` |
| `votekeeper/evidence.rs -39,3+69,22` | [port, T13, T15] | 66b9214ccb43995468ec8cdf | `pub fn get(&self, address: &Ctx::Address) -> Option<&Vec<D` → `pub open spec fn accused(&self) -> Seq<Ctx::Address> { sel` |
| `votekeeper/evidence.rs -44,7+93,24` | [port, T5, T8, T9, T13, T15] | eb330e91227ef54c62899ff4 | `pub fn is_full(&self, address: &Ctx::Address) -> bool { se` → `pub fn new() -> (r: Self) ensures r.wf(), forall∣a: Ctx::A` |
| `votekeeper/evidence.rs -54,18+120,41` | [port, T1, T6, T7, T8, T9, T13, T15] | 9d68c9b91463fb754dc36d1a | `pub fn add(&mut self, existing: SignedVote<Ctx>, conflicti` → `pub fn add(&mut self, existing: SignedVote<Ctx>, conflicti` |
| `votekeeper/evidence.rs -73,0+162,7` | [port, T1, T6, T7, T8, T9, T13] | 0cd00dd81328f41ec9ac9e93 | ∅ → `assert(evidence@ =~= p0.push((existing, conflicting))); se` |
| `votekeeper/evidence.rs -74,5+170,15` | [port, T1, T6, T7, T8, T9, T13] | 48ee743a883f8b7b40cf08a4 | `} else { self.map.insert( conflicting.validator_address().` → `assert(self.map.spec_get(a0) is Some); assert forall∣a: Ct` |
| `votekeeper/evidence.rs -83,10+189,4` | [port, T5, T13, T14, T15] | 0174051aa96a0776bbeac898 | `pub fn len(&self) -> usize { self.map.len() } pub fn iter(` → `pub fn len(&self) -> (r: usize) ensures r == self.accused(`. Omit the external iter reader. Keep len |
| `votekeeper/evidence.rs -95,27+195,1` | [port, T13, T14] | 43147e4166090d7d15974d04 | `impl<'a, Ctx> IntoIterator for &'a EvidenceMap<Ctx> where ` → `} // verus!`. Both owned and borrowed IntoIterator implementations and their associated types are omitted. No contracted caller consumes or iterates the map |
| `votekeeper/keeper.rs -2,0+2,9` | [port, T15] | 1bd400ee8d157fe36b51089b | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `votekeeper/keeper.rs -3,15+12,1` | [port, T5, T13] | 04f19fc18ce61122325507e9 | `use derive_where::derive_where; use thiserror::Error; use ` → `verus! {` |
| `votekeeper/keeper.rs -20,2+15,1` | [port, T15] | be1150c18a7f7318b5b9a59e | `pub enum Output<Value> {` → `pub enum Output<Id> {` |
| `votekeeper/keeper.rs -24,1+18,0` | [port, T15] | 7a9b74ed52f0f64a9bd81b34 | comments or attributes → ∅ |
| `votekeeper/keeper.rs -27,1+20,0` | [port, T15] | 7a9b74ed52f0f64a9bd81b34 | comments or attributes → ∅ |
| `votekeeper/keeper.rs -29,2+21,1` | [port, T15] | 7946642edad08f7ce6f0940a | `PolkaValue(Value),` → `PolkaValue(Id),` |
| `votekeeper/keeper.rs -33,1+24,0` | [port, T15] | 7a9b74ed52f0f64a9bd81b34 | comments or attributes → ∅ |
| `votekeeper/keeper.rs -35,2+25,1` | [port, T15] | 5df7f532faaf880c4a353f78 | `PrecommitValue(Value),` → `PrecommitValue(Id),` |
| `votekeeper/keeper.rs -39,0+28,26` | [port, T9, T15] | 225655b9831188bd9609f8e6 | ∅ → `} impl<Id: Leaf> Leaf for Output<Id> { fn clone(&self) -> ` |
| `votekeeper/keeper.rs -45,5+60,1` | [port, T15] | 4e0748a4b09742c9069e3671 | `pub struct PerRound<Ctx> where Ctx: Context, {` → `pub struct PerRound<Ctx: Context> {` |
| `votekeeper/keeper.rs -51,2+62,1` | [port, T15] | 9f9095446be45ead6ee88bfe | `votes: RoundVotes<Ctx>,` → `pub votes: RoundVotes<Ctx>,` |
| `votekeeper/keeper.rs -54,2+64,1` | [port, T15] | 452bdec2fe0c317eb86d38e1 | `addresses_weights: RoundWeights<Ctx::Address>,` → `pub addresses_weights: RoundWeights<Ctx::Address>,` |
| `votekeeper/keeper.rs -57,2+66,1` | [port, T15] | 62c4bba14e3bfa41efd9e6b4 | `received_votes: Vec<SignedVote<Ctx>>,` → `pub received_votes: Vec<SignedVote<Ctx>>,` |
| `votekeeper/keeper.rs -60,2+68,1` | [port, T5, T15] | 2143e0b6a962e2e2981f3b68 | `emitted_outputs: BTreeSet<Output<ValueId<Ctx>>>,` → `pub emitted_outputs: VecSet<Output<ValueId<Ctx>>>,` |
| `votekeeper/keeper.rs -63,5+70,1` | [port, T15] | 51a5f1a0b179754a741e1e90 | `polka_certificate: Option<PolkaCertificate<Ctx>>,` → `pub polka_certificate: Option<PolkaCertificate<Ctx>>,` |
| `votekeeper/keeper.rs -71,5+74,1` | [port, T15] | 3531b12e1533eea7a5e3076b | `pub enum RecordVoteError<Ctx> where Ctx: Context, {` → `pub enum RecordVoteError<Ctx: Context> {` |
| `votekeeper/keeper.rs -77,1+76,0` | [port, T15] | 805f23b5c4db994d6e06feaa | comments or attributes → ∅ |
| `votekeeper/keeper.rs -86,7+84,13` | [port, T13, T14, T15] | b223742f50b08af05ef225e2 | `impl<Ctx> PerRound<Ctx> where Ctx: Context, { pub fn new()` → `impl<Ctx: Context> PerRound<Ctx> { pub open spec fn wf(&se`. Omit the default constructor. Supply the expected vote count |
| `votekeeper/keeper.rs -96,3+100,13` | [port, T5, T8, T9, T13, T15] | b223eb17a4af5def02c14874 | `pub fn with_expected_number_of_votes(num_votes: usize) -> ` → `pub fn with_expected_number_of_votes(num_votes: usize, Tra` |
| `votekeeper/keeper.rs -100,1+114,6` | [port, T5, T8, T9, T13] | c1c37f18b136d6f4fd4e735c | `..Self::default()` → `emitted_outputs: VecSet::new(), polka_certificate: None, }` |
| `votekeeper/keeper.rs -102,0+121,35` | [port, T5, T6, T8, T9, T13, T15] | 91f6e5df4c60e4f479fa8562 | ∅ → `assert forall∣vals: Seq<(Ctx::Address, nat)>, r: Round∣ #[` |
| `votekeeper/keeper.rs -108,1+162,1` | [port, T1, T6, T9, T15] | a045fc5e7413b56bee333038 | comments or attributes → comments or attributes |
| `votekeeper/keeper.rs -112,9+166,24` | [port, T1, T6, T9, T13, T15] | 9c482c48727e01ab3fc64e50 | `pub fn add( &mut self, vote: SignedVote<Ctx>, weight: Weig` → `pub fn add(&mut self, vote: SignedVote<Ctx>, weight: Votin` |
| `votekeeper/keeper.rs -123,1+192,6` | [port, T1, T6, T9, T13] | f57ce87294b950c3b0a2b2f6 | `if self.received_votes[idx].value() != vote.value() {` → `proof { assert(seen::<Ctx>(kv)(vote.message.validator_addr` |
| `votekeeper/keeper.rs -130,3+204,2` | [port, T1, T6, T9, T13] | 804eba95caa31ce77442149a | `let old_value = existing.value().clone(); self.votes .repl` → `let old_value = existing.message.value().clone(); self.vot` |
| `votekeeper/keeper.rs -134,5+207,3` | [port, T1, T6, T9, T13] | b260ced98cb667d15155e9d4 | `self.received_votes[idx] = vote; return Err(RecordVoteErro` → `self.received_votes.set(idx, vote); assert(self.received_v` |
| `votekeeper/keeper.rs -141,4+212,1` | [port, T1, T6, T9] | 8f5190e3c545547824b4c9f6 | `return Err(RecordVoteError::ConflictingVote { existing, co` → `return Err(RecordVoteError::ConflictingVote { existing, co` |
| `votekeeper/keeper.rs -147,6+215,16` | [port, T1, T6, T9, T13, T15] | b541ff00120c54914e11582d | `if self.received_votes[idx].extension().is_none() && vote.` → `if self.received_votes[idx].message.extension().is_none() ` |
| `votekeeper/keeper.rs -158,1+236,1` | [port, T1, T6, T9, T13] | 61d2a930e1fc7b07509b693e | `self.votes.add_vote(&vote, weight);` → `self.votes.add_vote(&vote.message, weight, Ghost(vals), Gh` |
| `votekeeper/keeper.rs -161,2+239,1` | [port, T1, T6, T9] | c07e176f68de7c49dd3f5f71 | `self.addresses_weights .set_once(vote.validator_address(),` → `self.addresses_weights.set_once(vote.message.validator_add` |
| `votekeeper/keeper.rs -166,0+243,7` | [port, T1, T6, T9, T13] | 444d98bb41d6bedab74ab825 | ∅ → `proof { assert(self.received_votes@ =~= kv2); assert(added` |
| `votekeeper/keeper.rs -171,9+255,8` | [port, T6, T8, T9, T13, T15] | 5c149caa0ff835ce037742d0 | `pub fn get_vote<'a>( &'a self, vote_type: VoteType, addres` → `pub fn get_vote(&self, vote_type: VoteType, address: &Ctx:` |
| `votekeeper/keeper.rs -182,8+265,1` | [port, T13, T14] | 78d36d1781d0f6ab9627fe84 | `pub fn votes(&self) -> &RoundVotes<Ctx> { &self.votes } pu` → `pub fn received_votes(&self) -> (r: &Vec<SignedVote<Ctx>>)`. Omit votes, a field reader. Keep received_votes |
| `votekeeper/keeper.rs -192,20+268,4` | [port, T5, T6, T8, T9, T13, T14, T15] | d9e2cb9d8e7fb412a3a82b2a | `pub fn precommits_for_value(&self, value_id: &ValueId<Ctx>` → `pub fn precommits_for_value(&self, value_id: &ValueId<Ctx>`. Omit addresses_weights and emitted_outputs, both field readers. Keep precommits_for_value |
| `votekeeper/keeper.rs -214,2+274,46` | [port, T6, T13, T15] | c14e572c31781da6363a4b73 | `pub fn polka_certificate(&self) -> Option<&PolkaCertificat` → `pub fn polka_certificate(&self) -> (r: Option<&PolkaCertif` |
| `votekeeper/keeper.rs -219,8+323,3` | [port, T15] | b9217974fc2620c8340f076c | `pub struct VoteKeeper<Ctx> where Ctx: Context, { validator` → comments or attributes |
| `votekeeper/keeper.rs -228,2+327,2` | [port, T13, T15] | 172be4a2ad5447cb40edb35c | `threshold_params: ThresholdParams,` → `pub open spec fn two_thirds<A>(vals: Seq<(A, nat)>, w: nat` |
| `votekeeper/keeper.rs -231,13+330,5` | [port, T5, T13, T15] | 562e5a5986c213fb451dce82 | `per_round: BTreeMap<Round, PerRound<Ctx>>, commit_certific` → `pub open spec fn threshold_of<Ctx: Context>(vals: Seq<(Ctx` |
| `votekeeper/keeper.rs -246,3+337,43` | [port, T13, T15] | 83ef75420e9ff20186c5d2fb | `impl<Ctx> VoteKeeper<Ctx> where Ctx: Context,` → `pub open spec fn output_of<Id>(k: VoteType, th: Threshold<` |
| `votekeeper/keeper.rs -250,9+381,8` | [port, T5, T13] | 3717da15fb8a18f0eeb6f8e3 | `pub fn new(validator_set: Ctx::ValidatorSet, threshold_par` → `let (kv, kv1, r) = (p0.received_votes@, p1.received_votes@` |
| `votekeeper/keeper.rs -261,140+391,6` | [port, T5, T13, T14, T15] | 2635dc9bc76f2ead1e19eaaf | `pub fn validator_set(&self) -> &Ctx::ValidatorSet { &self.` → `assert forall∣id: ValueId<Ctx>∣ two_thirds(vals, #[trigger`. Omit validator_set, all_rounds and the unused count and maximum queries rounds and max_round. Other methods move within this file |
| `votekeeper/keeper.rs -402,168+398,0` | [port, T15] | 82cc63508b3d1ea2bd64ee79 | `let threshold = compute_threshold( vote.vote_type(), per_r` → ∅. Threshold, certificate and evidence operations move later in the file. See the token rows for each method |
| `votekeeper/keeper.rs -575,9+403,4` | [port, T8, T13] | 65bae6868f27acb18e742b5c | `fn compute_threshold<Ctx>( vote_type: VoteType, round: &Pe` → `fn compute_threshold<Ctx: Context>(vote_type: VoteType, ro` |
| `votekeeper/keeper.rs -585,1+408,1` | [port, T8, T13] | e70aff70b9f1a7a02cbe1b93 | `let weight = round.votes.get_weight(vote_type, value);` → `let weight = round.votes.get_weight(vote_type, value, Ghos` |
| `votekeeper/keeper.rs -587,3+410,5` | [port, T8, T15] | 7fee1fa0f05146aefa0dfef8 | `match value { NilOrVal::Val(value) if thresholds.quorum.is` → `if thresholds.quorum.is_met(weight, total_weight) { match ` |
| `votekeeper/keeper.rs -591,0+416,2` | [port, T8, T13] | 5e8f3961f3ff07de9a6ff83e | ∅ → `} else { let weight_sum = round.votes.weight_sum(vote_type` |
| `votekeeper/keeper.rs -592,10+419,4` | [port, T8] | e27b122676bd3d7bfb91ed22 | `NilOrVal::Nil if thresholds.quorum.is_met(weight, total_we` → `if thresholds.quorum.is_met(weight_sum, total_weight) { Th` |
| `votekeeper/keeper.rs -608,5+429,4` | [port, T1, T13, T15] | a924ac969459b2d8b2f28297 | `fn threshold_to_output<Value>( typ: VoteType, threshold: T` → `fn threshold_to_output<Id>(typ: VoteType, threshold: Thres` |
| `votekeeper/keeper.rs -635,0+455,518` | [port, T1, T4, T5, T6, T8, T9, T13, T15] | 623d368978c00e464c1878ef | ∅ → `pub struct VoteKeeper<Ctx: Context> { pub validator_set: C` |
| `votekeeper/round_votes.rs -1,1+1,7` | [port, T15] | 2408606d3bc1b44d4d73db08 | comments or attributes → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `votekeeper/round_votes.rs -3,1+9,1` | [port, T13] | b0247c09c5cb03d6a89863fb | `use derive_where::derive_where;` → `verus! {` |
| `votekeeper/round_votes.rs -5,7+11,1` | [port, T15] | 5ea3f8689e812c0b00aa0931 | `use malachitebft_core_types::{Context, NilOrVal, ValueId, ` → comments or attributes |
| `votekeeper/round_votes.rs -14,1+14,1` | [port, T15] | 659a1c132b4bd6a0272a3af5 | `prevotes: VoteCount<Ctx>,` → `pub prevotes: VoteCount<Ctx>,` |
| `votekeeper/round_votes.rs -16,1+16,24` | [port, T13, T15] | fc41b5c1bcf22d1a51379417 | `precommits: VoteCount<Ctx>,` → `pub precommits: VoteCount<Ctx>, } pub open spec fn votes_o` |
| `votekeeper/round_votes.rs -21,4+44,29` | [port, T13, T15] | fbdd501ed92a81dcf14c2aed | `pub fn new() -> Self { RoundVotes { prevotes: VoteCount::n` → `pub fn new() -> (r: Self) ensures forall∣vals: Seq<(Ctx::A` |
| `votekeeper/round_votes.rs -28,16+76,24` | [port, T13, T15] | 695eb4895982b5f40b3b756e | `pub fn prevotes(&self) -> &VoteCount<Ctx> { &self.prevotes` → `pub fn replace_vote(&mut self, vote_type: VoteType, old_va` |
| `votekeeper/round_votes.rs -47,19+103,5` | [port, T13, T15] | 12271dc8b26b6e5085319479 | `pub fn replace_vote( &mut self, vote_type: VoteType, old_v` → `pub fn get_weight(&self, vote_type: VoteType, value: &NilO` |
| `votekeeper/round_votes.rs -73,1+115,8` | [port, T13] | 14c6b4f50048c0839c965491 | `pub fn weight_sum(&self, vote_type: VoteType) -> Weight {` → `pub fn weight_sum(&self, vote_type: VoteType, Ghost(vals):` |
| `votekeeper/round_votes.rs -80,2+129,10` | [port, T13, T15] | 882627af4126b423390603a1 | `pub fn combined_weight(&self, value: &NilOrVal<ValueId<Ctx` → `pub fn combined_weight(&self, value: &NilOrVal<ValueId<Ctx` |
| `votekeeper/round_votes.rs -86,7+143,14` | [port, T13] | 45abaab72b9a8f0a4fca3640 | `pub fn is_threshold_met( &self, vote_type: VoteType, thres` → `pub fn is_threshold_met(&self, vote_type: VoteType, thresh` |
| `votekeeper/round_votes.rs -94,7+158,2` | [port, T15] | cede9632f915f5b349fe3c42 | `VoteType::Prevote => self .prevotes .is_threshold_met(thre` → `VoteType::Prevote => self.prevotes.is_threshold_met(thresh` |
| `votekeeper/round_votes.rs -105,9+164,1` | [port, T13, T14] | 9c2b4c7b392284994f29b228 | `impl<Ctx: Context> Default for RoundVotes<Ctx> { fn defaul` → `} // verus!`. Omit the Default wrapper. Use the constructor directly |
| `votekeeper/round_weights.rs -2,0+2,6` | [port, T15] | 7ba787088bc2ee716e48f888 | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `votekeeper/round_weights.rs -3,3+9,1` | [port, T5, T13] | 7c94ca72fbffb4d5c8ddaa21 | `use alloc::collections::BTreeMap; use crate::Weight;` → `verus! {` |
| `votekeeper/round_weights.rs -8,3+12,2` | [port, T5, T15] | 6497ce2571a89922279fa774 | `pub struct RoundWeights<Address> { map: BTreeMap<Address, ` → `pub struct RoundWeights<A> { pub map: VecMap<A, VotingPowe` |
| `votekeeper/round_weights.rs -13,7+16,6` | [port, T5, T13, T15] | 521862ae6857f7f4ebb26650 | `impl<Address> RoundWeights<Address> { pub fn new() -> Self` → `pub open spec fn weights_ok<Ctx: Context>(w: RoundWeights<` |
| `votekeeper/round_weights.rs -21,4+23,5` | [port, T5, T13, T14, T15] | 95d12d8089f4f33c57cf5f1f | `pub fn get_inner(&self) -> &BTreeMap<Address, Weight> { &s` → `impl<A: Leaf> RoundWeights<A> { pub fn new() -> (r: Self) `. Omit get_inner, an external map reader |
| `votekeeper/round_weights.rs -27,3+30,5` | [port, T1, T5, T9, T13, T15] | cb3f7c7d7af9c95d7cde2a9d | `pub fn set_once(&mut self, address: &Address, weight: Weig` → `pub fn set_once(&mut self, address: &A, weight: VotingPowe` |
| `votekeeper/round_weights.rs -31,1+36,1` | [port, T1, T5, T9] | 2a2e765ca394bdb665709f6f | `if !self.map.contains_key(address) {` → `if self.map.get(address).is_none() {` |
| `votekeeper/round_weights.rs -36,4+41,12` | [port, T1, T5, T8, T9, T13, T15] | 92ee098b57c22c181a879f09 | `pub fn get(&self, address: &Address) -> Weight where Addre` → `pub fn get(&self, address: &A) -> (r: VotingPower) require` |
| `votekeeper/round_weights.rs -41,6+54,16` | [port, T5, T8, T13] | e4ce0a2336478c8383d2e49b | `*self.map.get(address).unwrap_or(&0) } pub fn sum(&self) -` → `let e = &self.map.entries; let mut weight: VotingPower = 0` |
| `votekeeper/round_weights.rs -50,3+73,14` | [port, T13, T14, T15] | 56624b5e771322e0ea290855 | `impl<Address> Default for RoundWeights<Address> { fn defau` → `pub proof fn lemma_weights_sum<Ctx: Context>(w: RoundWeigh`. Omit the Default wrapper. Use the constructor directly |
| `votekeeper/round_weights.rs -54,0+88,20` | [port, T13] | 88ad43c9466ec06b1710a6cb | ∅ → `assert forall∣i: int, j: int, a: Ctx::Address∣ #![trigger ` |
| `votekeeper/round_weights.rs -55,0+109,2` | [port, T13] | 00c650378e9b2ebe342f9648 | ∅ → `} // verus!` |
| `votekeeper/value_weights.rs -2,0+2,4` | [port, T15] | e54b65a9d66219bf7b8b0d25 | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `votekeeper/value_weights.rs -3,3+7,1` | [port, T5, T13] | 7c94ca72fbffb4d5c8ddaa21 | `use alloc::collections::BTreeMap; use crate::Weight;` → `verus! {` |
| `votekeeper/value_weights.rs -8,3+10,2` | [port, T5, T15] | 24752c3cb5e9b726f7d0837f | `pub struct ValuesWeights<Value> { value_weights: BTreeMap<` → `pub struct ValuesWeights<V> { pub value_weights: VecMap<V,` |
| `votekeeper/value_weights.rs -13,6+14,6` | [port, T5, T13, T15] | ccbb7cbbb4a82b7f6c70c0eb | `impl<Value> ValuesWeights<Value> { pub fn new() -> ValuesW` → `impl<V: Leaf> ValuesWeights<V> { pub open spec fn wf(&self` |
| `votekeeper/value_weights.rs -21,0+22,5` | [port, T5, T13, T15] | 24ebe511c91e240ae2320604 | ∅ → `pub fn new() -> (r: Self) ensures r.wf(), r.value_weights.` |
| `votekeeper/value_weights.rs -22,3+28,6` | [port, T1, T6, T8, T11, T13, T15] | 0105f58d6ae2b1f0fb61f346 | `pub fn add(&mut self, value: Value, weight: Weight) -> Wei` → `pub fn add(&mut self, value: V, weight: VotingPower) -> (r` |
| `votekeeper/value_weights.rs -26,5+35,5` | [port, T1, T6, T8, T11, T15] | 19a90d9258a249d53818f7dd | `let entry = self.value_weights.entry(value).or_insert(0); ` → `let old_weight = match self.value_weights.get(&value) { So` |
| `votekeeper/value_weights.rs -33,8+42,7` | [port, T1, T6, T7, T8, T9, T11, T13, T15] | 9dfe0b97913679dc43acd4df | `pub fn sub(&mut self, value: &Value, weight: Weight) -> We` → `pub fn sub(&mut self, value: &V, weight: VotingPower) -> (` |
| `votekeeper/value_weights.rs -42,3+50,4` | [port, T1, T6, T7, T8, T9, T11, T15] | dfa3339ddda1f1ce4b50507d | `let Some(entry) = self.value_weights.get_mut(value) else {` → `let entry = match self.value_weights.get(value) { None => ` |
| `votekeeper/value_weights.rs -46,4+55,1` | [port, T1, T6, T7, T8, T9, T11] | acc0564b146d14f66e4f23b9 | `*entry = entry .checked_sub(weight) .expect("attempt to su` → `let remaining = entry.checked_sub(weight).unwrap();` |
| `votekeeper/value_weights.rs -52,0+58,2` | [port, T1, T6, T7, T8, T9, T11] | 6d0cda97e6cf5148c8f2f1e2 | ∅ → `} else { self.value_weights.insert(value.clone(), remainin` |
| `votekeeper/value_weights.rs -57,6+65,5` | [port, T1, T8, T13, T15] | 25f8a90c450e21aa650cc348 | `pub fn get(&self, value: &Value) -> Weight where Value: Or` → `pub fn get(&self, value: &V) -> (r: VotingPower) requires ` |
| `votekeeper/value_weights.rs -65,6+72,18` | [port, T5, T8, T9, T11, T13, T15] | 78627c9f1a3aa510dc554009 | `pub fn sum(&self) -> Weight { let mut weight: Weight = 0; ` → `pub fn sum(&self) -> (r: VotingPower) requires weight_sum(` |
| `votekeeper/value_weights.rs -72,0+91,1` | [port, T5, T8, T9, T11, T13] | 30f7e2a2909b9c9aea3f8260 | ∅ → `assert(e@.take(i as int) =~= e@);` |
| `votekeeper/value_weights.rs -76,3+96,10` | [port, T13, T14] | 048d6ada193d6c165cb0a2d1 | `impl<Value> Default for ValuesWeights<Value> { fn default(` → `pub proof fn lemma_weight_sum_take<K>(e: Seq<(K, u64)>, n:`. Omit the Default wrapper. Use the constructor directly |
| `votekeeper/value_weights.rs -82,50+109,1` | [port, T13] | f1d41790835e9621422d5daa | `mod tests { use super::*; fn values_weights() { let mut vw` → `} // verus!` |
| `state_machine/state.rs -2,0+2,8` | [port, T15] | 663b22d2eadc2c9d115312e6 | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `state_machine/state.rs -3,10+11,1` | [port, T13] | 87443f690270b49781224a9e | `use derive_where::derive_where; use crate::input::Input; u` → `verus! {` |
| `state_machine/state.rs -15,2+14,1` | [port, T15] | 37ad7167afab09b002179292 | `pub struct RoundValue<Value> {` → `pub struct RoundValue<V> {` |
| `state_machine/state.rs -18,1+16,1` | [port, T15] | 6db2e120d3f86fb81f3a6206 | `pub value: Value,` → `pub value: V,` |
| `state_machine/state.rs -23,1+21,1` | [port, T15] | 629aac504e190aaf6cd578b9 | `impl<Value> RoundValue<Value> {` → `impl<V> RoundValue<V> {` |
| `state_machine/state.rs -25,3+23,11` | [port, T1, T9, T13, T15] | 53caaf48d3ec7c8568e41425 | `pub fn new(value: Value, round: Round) -> Self { Self { va` → `pub fn new(value: V, round: Round) -> (r: Self) ensures r.` |
| `state_machine/state.rs -31,1+37,1` | [port, T15] | 20e7afd18dc25b4c733897ab | comments or attributes → comments or attributes |
| `state_machine/state.rs -33,1+39,5` | [port, T13] | 8f48e07dc0307f4449e66dcd | `bits: u8,` → `pub bits: u8, } pub open spec fn bit_of(k: TimeoutKind) ->` |
| `state_machine/state.rs -37,3+47,16` | [port, T9, T13, T15] | 71d5b615ba92f8422010d52a | `const PROPOSE_BIT: u8 = 1 << 0; const PREVOTE_BIT: u8 = 1 ` → `const PROPOSE_BIT: u8 = 1; const PREVOTE_BIT: u8 = 2; cons` |
| `state_machine/state.rs -42,1+65,4` | [port, T13] | 754cd0d206a13044effcb45e | `pub fn clear(&mut self) {` → `pub fn clear(&mut self) ensures self.bits == 0, forall∣k: ` |
| `state_machine/state.rs -51,1+77,6` | [port, T7, T8, T13, T15] | 16e99dae8dd4bc2bc8b03bb7 | `pub fn check(&mut self, timeout: TimeoutKind) -> bool {` → `pub fn check(&mut self, timeout: TimeoutKind) -> (b: bool)` |
| `state_machine/state.rs -54,1+85,9` | [port, T7, T8, T13] | 4001b9a3eae57f0ea7e9284b | `self.bits ∣= mask;` → `let ghost b0 = self.bits; self.bits = self.bits ∣ mask; pr` |
| `state_machine/state.rs -57,2+96,1` | [port, T7, T8, T15] | 19540eb729be1221f9cf7d6d | `debug_assert!(false, "Only Propose, Prevote, and Precommit` → comments or attributes |
| `state_machine/state.rs -67,1+105,3` | [port, T13] | f0c9803dc49bbd7acf754f5d | `const fn mask(timeout: TimeoutKind) -> Option<u8> {` → `const fn mask(timeout: TimeoutKind) -> (r: Option<u8>) ens` |
| `state_machine/state.rs -78,1+118,1` | [port, T15] | b841839dc02464dd3f927d73 | comments or attributes → comments or attributes |
| `state_machine/state.rs -98,5+138,2` | [port, T7, T15] | 2d4df885c4a0e424ad70b672 | `pub struct State<Ctx> where Ctx: Context, {` → `pub struct State<Ctx: Context> {` |
| `state_machine/state.rs -125,1+162,0` | [port, T15] | e1570675a0191f6ba3281186 | comments or attributes → ∅ |
| `state_machine/state.rs -127,5+163,0` | [port, T15] | 3257d535157575c88a24bcee | `pub traces: alloc::vec::Vec<Trace<Ctx>>,` → ∅ |
| `state_machine/state.rs -134,4+165,1` | [port, T15] | aa3712c153de35cc2ec24ab0 | `impl<Ctx> State<Ctx> where Ctx: Context, {` → `impl<Ctx: Context> State<Ctx> {` |
| `state_machine/state.rs -139,1+167,6` | [port, T7, T9, T13, T15] | 3b0736cd40515077fe24f055 | `pub fn new(height: Ctx::Height, round: Round) -> Self {` → `pub fn new(height: Ctx::Height, round: Round) -> (r: Self)` |
| `state_machine/state.rs -148,2+181,0` | [port, T15] | f0822527ea53ca046c161391 | `traces: alloc::vec::Vec::default(),` → ∅ |
| `state_machine/state.rs -154,3+185,9` | [port, T8, T13, T15] | eb88e1391ad18fbc0f0e28e4 | `pub fn with_round(mut self, round: Round) -> Self { self.u` → `pub fn with_round(self, round: Round) -> (r: Self) ensures` |
| `state_machine/state.rs -160,3+197,3` | [port, T13] | 2da8dc65f067db3465535822 | `pub fn with_step(self, step: Step) -> Self { Self { step, ` → `pub fn with_step(self, step: Step) -> (r: Self) ensures r ` |
| `state_machine/state.rs -168,3+205,6` | [port, T13] | a7eb44fb50271d1687fc6c1a | `pub fn check_timeout(&mut self, timeout: TimeoutKind) -> b` → `pub fn check_timeout(&mut self, timeout: TimeoutKind) -> (` |
| `state_machine/state.rs -173,1+213,5` | [port, T13] | 28c8767f478420ffbaa51cca | `pub fn update_round(&mut self, round: Round) {` → `pub fn update_round(&mut self, round: Round) ensures *self` |
| `state_machine/state.rs -179,5+223,26` | [port, T9, T13, T15] | f5acb1d31404652e0bae06b7 | `pub fn set_locked(self, value: Ctx::Value) -> Self { Self ` → `pub fn set_locked(self, value: Ctx::Value) -> (r: Self) en` |
| `state_machine/state.rs -186,32+251,6` | [port, T1, T4, T7, T13, T14, T15] | b8c421baad92a2e31cc15164 | `pub fn set_valid(self, value: Ctx::Value) -> Self { Self {` → `pub fn default() -> (r: Self) ensures r.round == Round::Ni`. Omit trace methods and storage. Keep the state updates |
| `state_machine/state.rs -220,7+259,7` | [port, T13, T15] | e0b383fb67c09834c7cb2018 | `impl<Ctx> Default for State<Ctx> where Ctx: Context, { fn ` → `pub open spec fn stepv(s: Step) -> n::Step { match s { Ste` |
| `state_machine/state.rs -228,0+267,14` | [port, T13, T15] | b83a7593c33adeb0731e1b94 | ∅ → `pub open spec fn at_v<Ctx: Context>(x: Option<RoundValue<C` |
| `state_machine/state_machine.rs -2,0+2,8` | [port, T15] | 1c64645b72ddc84a96024b3f | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `state_machine/state_machine.rs -3,7+11,1` | [port, T7, T13] | 0c304c14a63b98c7963c97d8 | `use malachitebft_core_types::{Context, NilOrVal, Proposal,` → `verus! {` |
| `state_machine/state_machine.rs -15,4+17,1` | [port, T15] | 661b05e1f03c5de2afaf7fb8 | `pub struct Info<'a, Ctx> where Ctx: Context, {` → `pub struct Info<'a, Ctx: Context> {` |
| `state_machine/state_machine.rs -27,4+26,1` | [port, T15] | defac0400a50bbd88e8da3dd | `impl<'a, Ctx> Info<'a, Ctx> where Ctx: Context, {` → `impl<'a, Ctx: Context> Info<'a, Ctx> {` |
| `state_machine/state_machine.rs -32,7+28,3` | [port, T13] | 8577b14f0f31edae20193488 | `pub fn new(input_round: Round, address: &'a Ctx::Address, ` → `pub fn new(input_round: Round, address: &'a Ctx::Address, ` |
| `state_machine/state_machine.rs -41,7+33,3` | [port, T13] | 24b14c9a87691f0c552f3388 | `pub fn new_proposer(input_round: Round, address: &'a Ctx::` → `pub fn new_proposer(input_round: Round, address: &'a Ctx::` |
| `state_machine/state_machine.rs -50,2+38,31` | [port, T1, T13, T15] | 278c3d9f17bf21c137a9e971 | `pub fn is_proposer(&self) -> bool { self.address == self.p` → `pub fn is_proposer(&self) -> (b: bool) ensures b == (*self` |
| `state_machine/state_machine.rs -55,0+72,112` | [port, T13, T15] | 5be8df977782c038adb7caf3 | ∅ → `pub open spec fn again<Ctx: Context>(s: State<Ctx>, p: Pro` |
| `state_machine/state_machine.rs -56,6+185,4` | [port, T1, T13, T15] | dfe754cf0a0e2316841e1ac2 | `fn is_valid_pol_round<Ctx>(state: &State<Ctx>, pol_round: ` → `fn is_valid_pol_round<Ctx: Context>(state: &State<Ctx>, po` |
| `state_machine/state_machine.rs -71,8+198,4` | [port, T1, T7, T8, T13, T15] | dedd7d5c81ca4d893b918e8b | `pub fn apply<Ctx>( ctx: &Ctx, mut state: State<Ctx>, info:` → `pub fn apply<Ctx: Context>(ctx: &Ctx, state: State<Ctx>, i` |
| `state_machine/state_machine.rs -80,0+203,1` | [port, T1, T7, T8] | 9f58759176578134bf0ebfca | ∅ → `let mut state = state;` |
| `state_machine/state_machine.rs -91,2+215,0` | [port, T7, T15] | cb8e91c4d14db6dc8ef076b0 | `debug_trace!(state, Line::L11Proposer);` → ∅ |
| `state_machine/state_machine.rs -100,2+222,0` | [port, T7, T15] | 3a2a8b6baf37ec627c54640c | `debug_trace!(state, Line::L11NonProposer);` → ∅ |
| `state_machine/state_machine.rs -113,2+233,1` | [port, T1, T7, T8, T15] | 8aa6f4f111c48862aebe0f69 | `debug_assert!(info.is_proposer());` → comments or attributes |
| `state_machine/state_machine.rs -122,2+241,0` | [port, T7, T15] | 46490bf10fe2738b63f7c2c4 | `debug_trace!(state, Line::L22);` → ∅ |
| `state_machine/state_machine.rs -136,1+253,0` | [port, T7, T15] | d8b89e91065f564a937d6bd9 | `debug_trace!(state, Line::L28ValidProposal);` → ∅ |
| `state_machine/state_machine.rs -144,3+260,0` | [port, T7, T15] | b5fb1bc51b42cecca1cab560 | `debug_trace!(state, Line::L28InvalidProposal); debug_trace` → ∅ |
| `state_machine/state_machine.rs -153,2+266,0` | [port, T7, T15] | f6e1221380b9ef3004208645 | `debug_trace!(state, Line::L59Proposer);` → ∅ |
| `state_machine/state_machine.rs -161,2+272,0` | [port, T7, T15] | 5e16a489a62c92e92bdf215f | `debug_trace!(state, Line::L59NonProposer);` → ∅ |
| `state_machine/state_machine.rs -172,3+281,0` | [port, T7, T15] | 27959a1731f7dad952a2862d | `debug_trace!(state, Line::L34); debug_trace!(state, Line::` → ∅ |
| `state_machine/state_machine.rs -180,2+286,0` | [port, T7, T15] | 672bde0c945c227fd35580ca | `debug_trace!(state, Line::L45);` → ∅ |
| `state_machine/state_machine.rs -188,2+292,0` | [port, T7, T15] | 2eeb37b3a18f79b999df936f | `debug_trace!(state, Line::L36ValidProposal);` → ∅ |
| `state_machine/state_machine.rs -195,2+297,0` | [port, T7, T15] | 05bbf827b0a1050da40acca8 | `debug_trace!(state, Line::L61);` → ∅ |
| `state_machine/state_machine.rs -207,1+307,0` | [port, T7, T15] | 7197bde92f3f5868ff93411f | `debug_trace!(state, Line::L36ValidProposal);` → ∅ |
| `state_machine/state_machine.rs -222,1+321,0` | [port, T7, T15] | f22c963de3b9be6921d41f2c | `debug_trace!(state, Line::L48);` → ∅ |
| `state_machine/state_machine.rs -228,1+326,0` | [port, T7, T15] | 1138223f785197a3451d38af | `debug_trace!(state, Line::L67);` → ∅ |
| `state_machine/state_machine.rs -233,2+330,1` | [port, T1, T7, T8] | b63ca29d01c8c5fa6df50781 | `(_, Input::SkipRound(round)) if state.round < round => { d` → `(_, Input::SkipRound(round)) if state.round.lt(&round) => ` |
| `state_machine/state_machine.rs -241,1+337,0` | [port, T7, T15] | b125ce3111ef8f0f17544ac3 | `debug_trace!(state, Line::L49);` → ∅ |
| `state_machine/state_machine.rs -254,0+349,11` | [port, T13, T15] | b4ac28a649371dbea7e8b275 | ∅ → `pub open spec fn gives<Ctx: Context>(t: Transition<Ctx>, s` |
| `state_machine/state_machine.rs -260,7+366,8` | [port, T1, T7, T8, T13, T15] | 6980d8f80fcb8f3d38942734 | `pub fn propose_valid_or_get_value<Ctx>( ctx: &Ctx, mut sta` → `pub fn propose_valid_or_get_value<Ctx: Context>(ctx: &Ctx,` |
| `state_machine/state_machine.rs -268,2+375,2` | [port, T1, T7, T8, T13] | 59a66aca04f9c5b72942049f | `debug_trace!(state, Line::L14);` → `let mut state = state; let ghost s0 = state;` |
| `state_machine/state_machine.rs -274,10+381,1` | [port, T1, T7, T8] | 21c233ef965988ad40a8de5b | `let proposal = Output::proposal( ctx, state.height, state.` → `let proposal = Output::proposal(ctx, state.height.clone(),` |
| `state_machine/state_machine.rs -285,0+383,1` | [port, T1, T7, T8, T13] | 31d5d8c8f4a54ed440a4f6c6 | ∅ → `assert(timers_v(state.scheduled_timeouts) =~= ISet::empty(` |
| `state_machine/state_machine.rs -289,6+388,1` | [port, T1, T7, T8] | 6b095bb76437d600f371eb2a | `let output = Output::get_value_and_schedule_timeout( state` → `let output = Output::get_value_and_schedule_timeout(state.` |
| `state_machine/state_machine.rs -296,0+390,1` | [port, T1, T7, T8, T15] | 42d60dc512f3b49ab80724da | ∅ → comments or attributes |
| `state_machine/state_machine.rs -297,1+392,2` | [port, T1, T7, T8, T13] | ae990254af2260758d71a97b | `debug_assert!(newly_scheduled);` → `assert(newly_scheduled); assert(timers_v(state.scheduled_t` |
| `state_machine/state_machine.rs -307,8+403,3` | [port, T1, T7, T8, T13, T15] | 7de5eccb0e37f98b6a3c8c2b | `pub fn propose<Ctx>( ctx: &Ctx, mut state: State<Ctx>, val` → `pub fn propose<Ctx: Context>(ctx: &Ctx, state: State<Ctx>,` |
| `state_machine/state_machine.rs -316,8+407,1` | [port, T1, T7, T8] | fb53508343a2cdb7891a7a0d | `let proposal = Output::proposal( ctx, state.height, state.` → `let proposal = Output::proposal(ctx, state.height.clone(),` |
| `state_machine/state_machine.rs -325,1+409,0` | [port, T7, T15] | b2fd6412710415d5691a8447 | `debug_trace!(state, Line::L19);` → ∅ |
| `state_machine/state_machine.rs -337,8+420,4` | [port, T1, T7, T8, T11, T13, T15] | 0f5be03ffbb5242b40e5cb8a | `pub fn prevote<Ctx>( ctx: &Ctx, mut state: State<Ctx>, add` → `pub fn prevote<Ctx: Context>(ctx: &Ctx, state: State<Ctx>,` |
| `state_machine/state_machine.rs -347,1+426,1` | [port, T1, T7, T8, T11, T13] | bbc300c83b564f0002a46d6b | `assert_eq!(vr, Round::Nil);` → `assert(vr == Round::Nil);` |
| `state_machine/state_machine.rs -350,1+429,1` | [port, T1, T7, T8, T11] | 111185673aad3a12d2bb7a4d | `Some(locked) if locked.value.id() == proposed => {` → `Some(locked) if locked.value.id().eq(&proposed) => {` |
| `state_machine/state_machine.rs -352,1+431,0` | [port, T7, T15] | ecf828a2b7e2023bf0bdcad1 | `debug_trace!(state, Line::L24ValidAndLockedValue);` → ∅ |
| `state_machine/state_machine.rs -357,1+435,0` | [port, T7, T15] | bde56e3f68092949cfa49d1a | `debug_trace!(state, Line::L26ValidAndLockedValue);` → ∅ |
| `state_machine/state_machine.rs -362,1+439,0` | [port, T7, T15] | 68511b5efa9345960b4f9eec | `debug_trace!(state, Line::L24ValidNoLockedRound);` → ∅ |
| `state_machine/state_machine.rs -367,1+443,1` | [port, T1, T7, T8, T11] | a915b1a39c1f169f56632c54 | `let output = Output::prevote(ctx, state.height, state.roun` → `let output = Output::prevote(ctx, state.height.clone(), st` |
| `state_machine/state_machine.rs -375,8+451,4` | [port, T1, T2, T7, T8, T11, T13, T15] | 6bb47af05a24c5729b400fab | `pub fn prevote_previous<Ctx>( ctx: &Ctx, mut state: State<` → `pub fn prevote_previous<Ctx: Context>(ctx: &Ctx, state: St` |
| `state_machine/state_machine.rs -385,2+457,2` | [port, T1, T2, T7, T8, T11, T13] | 6b582d321a58a3bc710e573a | `assert!(vr >= Round::Some(0)); assert!(vr < proposal.round` → `assert(rv(vr) >= rv(Round::Some(0))); assert(rv(vr) < rv(p` |
| `state_machine/state_machine.rs -390,1+462,1` | [port, T1, T2, T7, T8, T11] | 8558177d3914ffaef89074fc | `Some(locked) if locked.round <= vr => {` → `Some(locked) if locked.round.le(&vr) => {` |
| `state_machine/state_machine.rs -392,1+464,0` | [port, T7, T15] | c668f9578f0a9c0a431ab1ae | `debug_trace!(state, Line::L30ValidLockedRound);` → ∅ |
| `state_machine/state_machine.rs -395,1+466,1` | [port, T1, T2, T7, T8, T11] | 28b5932bc617c43f218322e0 | `Some(locked) if locked.value.id() == proposed => {` → `Some(locked) if locked.value.id().eq(&proposed) => {` |
| `state_machine/state_machine.rs -397,1+468,0` | [port, T7, T15] | 0f160bd32bbba633a7be6365 | `debug_trace!(state, Line::L30ValidLockedValue);` → ∅ |
| `state_machine/state_machine.rs -402,1+472,0` | [port, T7, T15] | 5f02b52ee64614ba3e15940d | `debug_trace!(state, Line::L32InvalidValue);` → ∅ |
| `state_machine/state_machine.rs -407,1+476,0` | [port, T7, T15] | 0e20c836c418acacef72d579 | `debug_trace!(state, Line::L30ValidNoLockedRound);` → ∅ |
| `state_machine/state_machine.rs -412,1+480,1` | [port, T1, T2, T7, T8, T11] | 051ec9b3f0161ec8b20c1f3c | `let output = Output::Vote(ctx.new_prevote(state.height, st` → `let output = Output::Vote(new_prevote(ctx, state.height.cl` |
| `state_machine/state_machine.rs -419,3+487,3` | [port, T1, T2, T13, T15] | 5ea0f6cc0400a470f7ce9fc2 | `pub fn prevote_nil<Ctx>(ctx: &Ctx, state: State<Ctx>, addr` → `pub fn prevote_nil<Ctx: Context>(ctx: &Ctx, state: State<C` |
| `state_machine/state_machine.rs -423,2+491,1` | [port, T1, T2] | 8c8e49bb4049c4a7ee4f09ea | `let output = Output::Vote(ctx.new_prevote(state.height, st` → `let output = Output::Vote(new_prevote(ctx, state.height.cl` |
| `state_machine/state_machine.rs -439,8+506,9` | [port, T1, T13, T15] | f26a42e586dc528a930474e5 | `pub fn precommit<Ctx>( ctx: &Ctx, state: State<Ctx>, addre` → `pub fn precommit<Ctx: Context>(ctx: &Ctx, state: State<Ctx` |
| `state_machine/state_machine.rs -453,7+521,1` | [port, T1] | 8ab816118b91a1e5f8630f95 | `let output = Output::precommit( ctx, state.height, state.r` → `let output = Output::precommit(ctx, state.height.clone(), ` |
| `state_machine/state_machine.rs -472,3+534,3` | [port, T1, T2, T13, T15] | 49034f6b595c7ff8b119fc36 | `pub fn precommit_nil<Ctx>(ctx: &Ctx, state: State<Ctx>, ad` → `pub fn precommit_nil<Ctx: Context>(ctx: &Ctx, state: State` |
| `state_machine/state_machine.rs -476,2+538,1` | [port, T1, T2] | 8fff3f04e8bf07028773c26e | `let output = Output::Vote(ctx.new_precommit(state.height, ` → `let output = Output::Vote(new_precommit(ctx, state.height.` |
| `state_machine/state_machine.rs -491,3+552,4` | [port, T7, T8, T13, T15] | 014cb4d2d0fef4aaf2456d53 | `pub fn schedule_timeout_propose<Ctx>(mut state: State<Ctx>` → `pub fn schedule_timeout_propose<Ctx: Context>(state: State` |
| `state_machine/state_machine.rs -495,2+557,2` | [port, T7, T8, T15] | 97c8b53f75d10cb7c877dab4 | `debug_trace!(state, Line::L21ProposeTimeoutScheduled);` → `let mut state = state;` |
| `state_machine/state_machine.rs -498,1+560,2` | [port, T7, T8, T13] | e999a758fb4b9f2ce163cd12 | `debug_assert!(newly_scheduled);` → `assert(newly_scheduled); assert(timers_v(state.scheduled_t` |
| `state_machine/state_machine.rs -508,3+571,7` | [port, T8, T13, T15] | cee2283191537eb5f66efe0b | `pub fn schedule_timeout_prevote<Ctx>(mut state: State<Ctx>` → `pub fn schedule_timeout_prevote<Ctx: Context>(state: State` |
| `state_machine/state_machine.rs -512,0+579,2` | [port, T8, T13] | e74164be99d5b3625cb75e07 | ∅ → `let mut state = state; let ghost tm = timers_v(state.sched` |
| `state_machine/state_machine.rs -513,0+582,1` | [port, T8, T13] | a18b700186beca092bb608c1 | ∅ → `assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Cl` |
| `state_machine/state_machine.rs -516,0+586,1` | [port, T8, T13] | a18b700186beca092bb608c1 | ∅ → `assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Cl` |
| `state_machine/state_machine.rs -525,3+596,7` | [port, T8, T13, T15] | eaf55d5e3284920ed0a777ad | `pub fn schedule_timeout_precommit<Ctx>(mut state: State<Ct` → `pub fn schedule_timeout_precommit<Ctx: Context>(state: Sta` |
| `state_machine/state_machine.rs -529,0+604,2` | [port, T8, T13] | e74164be99d5b3625cb75e07 | ∅ → `let mut state = state; let ghost tm = timers_v(state.sched` |
| `state_machine/state_machine.rs -530,0+607,1` | [port, T8, T13] | 2e3ad76867ed0af425e01469 | ∅ → `assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Cl` |
| `state_machine/state_machine.rs -533,0+611,1` | [port, T8, T13] | 2e3ad76867ed0af425e01469 | ∅ → `assert(timers_v(state.scheduled_timeouts) =~= tm.insert(Cl` |
| `state_machine/state_machine.rs -547,6+626,3` | [port, T13] | 4f798b1a5841d807dfc7b5ec | `pub fn set_valid_value<Ctx>(state: State<Ctx>, proposal: &` → `pub fn set_valid_value<Ctx: Context>(state: State<Ctx>, pr` |
| `state_machine/state_machine.rs -562,3+638,2` | [port, T13] | 54c47935a86753b8f88c3095 | `pub fn round_skip<Ctx>(state: State<Ctx>, round: Round) ->` → `pub fn round_skip<Ctx: Context>(state: State<Ctx>, round: ` |
| `state_machine/state_machine.rs -567,0+642,1` | [port, T13] | c5eac0a6ffee5528896c3ace | ∅ → `assert(timers_v(new_state.scheduled_timeouts) =~= ISet::em` |
| `state_machine/state_machine.rs -573,3+649,7` | [port, T1, T13, T15] | f54bc9b57464414a768bd86f | `pub fn commit<Ctx>(state: State<Ctx>, round: Round, propos` → `pub fn commit<Ctx: Context>(state: State<Ctx>, round: Roun` |
| `state_machine/state_machine.rs -579,1+659,1` | [port, T1] | 6843d3206bbc1ae7aa940de4 | `Some(decision) if decision.value.id() == proposal.value().` → `Some(decision) if decision.value.id().eq(&proposal.value()` |
| `state_machine/state_machine.rs -592,0+672,2` | [port, T13] | 00c650378e9b2ebe342f9648 | ∅ → `} // verus!` |
| `state_machine/input.rs -2,0+2,2` | [port, T15] | 9f8fd23ea445d9c66a3f2c40 | ∅ → `use vstd::prelude::*; use super::super::types::*;` |
| `state_machine/input.rs -3,3+5,1` | [port, T13] | 34544545d2116c91d5f0f968 | `use derive_where::derive_where; use malachitebft_core_type` → `verus! {` |
| `state_machine/input.rs -8,5+8,1` | [port, T15] | 11cb75a4dd44e441333491e2 | `pub enum Input<Ctx> where Ctx: Context, {` → `pub enum Input<Ctx: Context> {` |
| `state_machine/input.rs -26,1+22,1` | [port, T15] | f0564ace00f9d6864eef887f | `Proposal(Ctx::Proposal),` → `Proposal(Proposal<Ctx>),` |
| `state_machine/input.rs -34,1+30,1` | [port, T15] | 2f66beed62341cd5918b81da | `ProposalAndPolkaPrevious(Ctx::Proposal),` → `ProposalAndPolkaPrevious(Proposal<Ctx>),` |
| `state_machine/input.rs -38,1+34,1` | [port, T15] | 57f6416d04752b7b57db46bc | `InvalidProposalAndPolkaPrevious(Ctx::Proposal),` → `InvalidProposalAndPolkaPrevious(Proposal<Ctx>),` |
| `state_machine/input.rs -50,1+46,1` | [port, T15] | 198ab66c4b932dcacabf79d9 | `ProposalAndPolkaCurrent(Ctx::Proposal),` → `ProposalAndPolkaCurrent(Proposal<Ctx>),` |
| `state_machine/input.rs -58,1+54,1` | [port, T15] | 82b5b54a08aa37bedcdeaccc | `ProposalAndPrecommitValue(Ctx::Proposal),` → `ProposalAndPrecommitValue(Proposal<Ctx>),` |
| `state_machine/input.rs -76,0+72,2` | [port, T13] | 00c650378e9b2ebe342f9648 | ∅ → `} // verus!` |
| `state_machine/output.rs -2,0+2,4` | [port, T15] | 38cab64edea87023f7ace43e | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `state_machine/output.rs -3,3+7,1` | [port, T13] | 7a1327a0504ebf315b9f85f2 | `use derive_where::derive_where; use malachitebft_core_type` → `verus! {` |
| `state_machine/output.rs -8,5+10,1` | [port, T15] | 38daa1561f0cff449c1ac32d | `pub enum Output<Ctx> where Ctx: Context, {` → `pub enum Output<Ctx: Context> {` |
| `state_machine/output.rs -17,1+15,1` | [port, T15] | f0564ace00f9d6864eef887f | `Proposal(Ctx::Proposal),` → `Proposal(Proposal<Ctx>),` |
| `state_machine/output.rs -20,1+18,1` | [port, T15] | 4ffad1fcfee5bf8d254d73e8 | `Vote(Ctx::Vote),` → `Vote(Vote<Ctx>),` |
| `state_machine/output.rs -30,1+28,22` | [port, T13, T15] | a0949a901b6cc46ec99ad01d | `Decision(Round, Ctx::Proposal),` → `Decision(Round, Proposal<Ctx>), } pub open spec fn clock_o` |
| `state_machine/output.rs -35,10+54,4` | [port, T2, T13, T15] | 823200b47f03b3824396aef9 | `pub fn proposal( ctx: &Ctx, height: Ctx::Height, round: Ro` → `pub fn proposal(ctx: &Ctx, height: Ctx::Height, round: Rou` |
| `state_machine/output.rs -47,9+60,4` | [port, T2, T13, T15] | 4f11cab19a9453c39e0bed34 | `pub fn prevote( ctx: &Ctx, height: Ctx::Height, round: Rou` → `pub fn prevote(ctx: &Ctx, height: Ctx::Height, round: Roun` |
| `state_machine/output.rs -58,9+66,4` | [port, T2, T13, T15] | e677e16656d8f6e1ff9ed2dd | `pub fn precommit( ctx: &Ctx, height: Ctx::Height, round: R` → `pub fn precommit(ctx: &Ctx, height: Ctx::Height, round: Ro` |
| `state_machine/output.rs -69,3+72,3` | [port, T13] | 1c8f58ca06d2a901fe72c0f9 | `pub fn schedule_timeout(round: Round, step: TimeoutKind) -` → `pub fn schedule_timeout(round: Round, step: TimeoutKind) -` |
| `state_machine/output.rs -74,7+77,3` | [port, T13] | d9fe9b7c8fa3748b560f9ad9 | `pub fn get_value_and_schedule_timeout( height: Ctx::Height` → `pub fn get_value_and_schedule_timeout(height: Ctx::Height,` |
| `state_machine/output.rs -83,3+82,3` | [port, T13] | 9d244e6142ac192473be1301 | `pub fn decision(round: Round, proposal: Ctx::Proposal) -> ` → `pub fn decision(round: Round, proposal: Proposal<Ctx>) -> ` |
| `state_machine/output.rs -87,0+86,2` | [port, T13] | 00c650378e9b2ebe342f9648 | ∅ → `} // verus!` |
| `state_machine/transition.rs -2,0+2,4` | [port, T15] | a1c726ed7b0c9f59c3dd1289 | ∅ → `use vstd::prelude::*; use super::super::types::*; use supe` |
| `state_machine/transition.rs -3,4+7,1` | [port, T13] | 6bbce89749add5568c3d257a | `use malachitebft_core_types::Context; use crate::output::O` → `verus! {` |
| `state_machine/transition.rs -9,5+10,1` | [port, T15] | 49c197c6db6adece05ed2f7c | `pub struct Transition<Ctx> where Ctx: Context, {` → `pub struct Transition<Ctx: Context> {` |
| `state_machine/transition.rs -22,4+19,1` | [port, T15] | 0a020868a1e29c39a23a26cb | `impl<Ctx> Transition<Ctx> where Ctx: Context, {` → `impl<Ctx: Context> Transition<Ctx> {` |
| `state_machine/transition.rs -27,7+21,3` | [port, T13] | b02d18a4f30af0edb849ec02 | `pub fn to(next_state: State<Ctx>) -> Self { Self { next_st` → `pub fn to(next_state: State<Ctx>) -> (r: Self) ensures r =` |
| `state_machine/transition.rs -36,7+26,3` | [port, T13] | e55bbdeba4a8c4c9b2857214 | `pub fn invalid(next_state: State<Ctx>) -> Self { Self { ne` → `pub fn invalid(next_state: State<Ctx>) -> (r: Self) ensure` |
| `state_machine/transition.rs -45,4+31,4` | [port, T8, T13, T15] | 92bc17352ec1ec64193a169a | `pub fn with_output(mut self, output: Output<Ctx>) -> Self ` → `pub fn with_output(self, output: Output<Ctx>) -> (r: Self)` |
| `state_machine/transition.rs -50,0+36,2` | [port, T13] | 00c650378e9b2ebe342f9648 | ∅ → `} // verus!` |
| `types.rs -1,7+1,3` | [port, T5, T15] | 307dcbcc7ec0d55585243034 | `use alloc::collections::BTreeMap; use alloc::string::ToStr` → `use vstd::prelude::*; use crate::protocol::Tendermint::typ` |
| `types.rs -9,4+5,1` | [port, T13] | a7418f19a3533a75e4dca58d | `use crate::{ BoxError, Context, NilOrVal, Round, Signature` → `verus! {` |
| `types.rs -14,7+7,12` | [port, T13, T15] | 71459cc0eb90da60e1d9cacc | `pub struct CommitSignature<Ctx: Context> { pub address: Ct` → `pub trait Leaf: Sized { fn clone(&self) -> (r: Self) ensur` |
| `types.rs -23,5+21,9` | [port, T13, T15] | 305b6448604fe2a049f1d070 | `impl<Ctx: Context> CommitSignature<Ctx> { pub fn new(addre` → `pub trait Height: Leaf { spec fn below(&self, other: &Self` |
| `types.rs -30,11+32,8` | [port, T1, T13, T15] | bebd6888db1b2587ef12c116 | `pub struct CommitCertificate<Ctx: Context> { pub height: C` → `pub trait Value: Leaf { type Id: Leaf; spec fn spec_id(&se` |
| `types.rs -43,24+42,1` | [port, T14, T15] | 0c642a9551254576648ce598 | `impl<Ctx: Context> CommitCertificate<Ctx> { pub fn new( he` → `pub type VotingPower = u64;`. Omit the unused CommitCertificate constructor |
| `types.rs -68,20+44,4` | [port, T2, T14, T15] | 5b20527c90d71b5eb9b3b738 | `Self { height, round, value_id, commit_signatures, } } pub` → `pub struct Validator<A> { pub address: A, pub voting_power`. Omit the external certificate vote iterator |
| `types.rs -90,20+50,10` | [port, T2, T13, T15] | ac20d0e93dcc9980ab1dd629 | `pub struct ExtendedCommitSignature<Ctx: Context> { pub add` → `impl<A> Validator<A> { pub fn address(&self) -> (r: &A) en` |
| `types.rs -112,13+62,3` | [port, T13, T15] | 7aa07abd834a3a79ef1b3d70 | `impl<Ctx: Context> ExtendedCommitSignature<Ctx> { pub fn n` → `pub open spec fn powers<A>(vals: Seq<Validator<A>>) -> Seq` |
| `types.rs -127,23+67,20` | [port, T1, T2, T13, T15] | 611f8c08fed99f5514c6162e | `pub struct ExtendedCommitCertificate<Ctx: Context> { pub h` → `pub trait ValidatorSet<A: Leaf>: Leaf { spec fn vals(&self` |
| `types.rs -152,104+89,11` | [port, T1, T2, T5, T14, T15] | 8022b59a6c0545ed78569c41 | `impl<Ctx: Context> ExtendedCommitCertificate<Ctx> { pub fn` → `pub trait Context: Sized { type Address: Leaf; type Height`. Omit external construction, sorting and extension queries. Keep trimming |
| `types.rs -258,490+102,0` | [port, T14, T15] | 85aacac35ea25324157ec40d | `pub struct PolkaSignature<Ctx: Context> { pub address: Ctx` → ∅. Regroup certificate and host types in this file. Omit external helpers including RoundCertificate::votes |
| `types.rs -750,2+104,3` | [port, T1, T2, T15] | e9140e6b981841b6bcd75e2c | `pub type PublicKey<Ctx> = <<Ctx as Context>::SigningScheme` → comments or attributes |
| `types.rs -753,131+108,1` | [port, T14, T15] | 7056f79af4b24f18f3554ac9 | `pub type PrivateKey<Ctx> = <<Ctx as Context>::SigningSchem` → comments or attributes. Use proposal fields. Omit take_value and unused verdict conversions |
| `types.rs -887,1+112,0` | [port, T15] | 7a9b74ed52f0f64a9bd81b34 | comments or attributes → ∅ |
| `types.rs -892,0+116,5` | [port, T1, T2, T13, T15] | 26d73731703aa7b0c143b6fa | ∅ → `pub open spec fn rv(r: Round) -> int { match r { Round::Ni` |
| `types.rs -893,2+122,3` | [port, T13] | 3be8e0aeb141e4e00f6e1827 | `pub const ZERO: Self = Self::Some(0);` → `pub const fn new(round: u32) -> (r: Self) ensures r == Rou` |
| `types.rs -896,21+126,3` | [port, T13, T14, T15] | e34a5a2af6b0c5ee72a17c2a | `pub const fn new(round: u32) -> Self { Self::Some(round) }` → `pub fn as_i64(&self) -> (r: i64) ensures r == rv(*self), {`. Omit as_u32. Keep the constructor and as_i64 |
| `types.rs -923,4+135,3` | [port, T13] | 53bfdad939c5b75c6b73ac98 | `pub fn is_defined(&self) -> bool { matches!(self, Round::S` → `pub fn is_defined(&self) -> (b: bool) ensures b == (rv(*se` |
| `types.rs -928,4+139,3` | [port, T13] | a1895012ff407f256e66cb5e | `pub fn is_nil(&self) -> bool { matches!(self, Round::Nil) ` → `pub fn is_nil(&self) -> (b: bool) ensures b == (*self == R` |
| `types.rs -933,5+143,5` | [port, T9, T13, T15] | 67b144c11e36b6b62418ed4a | `pub fn increment(&self) -> Round {` → `pub fn increment(&self) -> (r: Round) requires rv(*self) <` |
| `types.rs -940,1+150,1` | [port, T9] | 8981112b7f97df101bd386e1 | `Round::Some(r) => Round::new(r + 1),` → `Round::Some(r) => Round::new(*r + 1),` |
| `types.rs -944,22+154,32` | [port, T9, T13, T14, T15] | 0f13a9b5ff1df4c20eec0b25 | `pub fn or(&self, round: Round) -> Round { match self { Rou` → `pub fn lt(&self, other: &Round) -> (b: bool) ensures b == `. Omit unused Round::or |
| `types.rs -967,22+187,6` | [port, T9, T14, T15] | 7c4e95de8b8e0579b5fa2462 | `pub fn or_else(&self, f: impl FnOnce() -> Round) -> Round ` → `fn eq(&self, other: &Self) -> (b: bool) { match (self, oth`. Omit unused Round::or_else |
| `types.rs -993,3+197,31` | [port, T2, T9, T13, T14, T15] | 2c412d65105f7f6529767d3b | `impl From<u32> for Round { fn from(round: u32) -> Self { R` → `pub enum VoteType { Prevote, Precommit } pub struct Signed`. Omit convenience conversions outside the contracted calls. The type table and function rows identify the retained operations |
| `types.rs -999,5+231,532` | [port, T1, T2, T3, T8, T9, T11, T13, T14, T15] | e391f776ea5202c3d6cfc042 | `impl From<Option<u32>> for Round { fn from(round: Option<u` → `pub struct Vote<Ctx: Context> { pub typ: VoteType, pub hei`. Omit convenience conversions outside the contracted calls. The type table and function rows identify the retained operations |
| `types.rs -1008,3+767,3` | [port, T14, T15] | e9c95095c6708aaadb6d5d26 | `impl From<i64> for Round { fn from(round: i64) -> Self { a` → comments or attributes. Omit convenience conversions outside the contracted calls. The type table and function rows identify the retained operations |
| `types.rs -1012,6+771,7` | [port, T4, T13, T15] | f8fe7eec666d8ad405145c1d | `if round < 0 { Round::Nil } else { Round::new(round as u32` → `pub fn replace<T>(dst: &mut T, src: T) -> (r: T) ensures r` |
| `types.rs -1020,3+780,13` | [port, T9, T13, T14, T15] | 15bad4020e19fc89cc84c6a8 | `impl PartialOrd for Round { fn partial_cmp(&self, other: &` → `pub fn clone_vec<T: Leaf>(v: &Vec<T>) -> (r: Vec<T>) ensur`. Omit PartialOrd. Retain the round comparison used by the core |
| `types.rs -1024,0+794,2` | [port, T9, T13] | c02c95eb43595d0765b27ee3 | ∅ → `assert(v@.take(i as int) =~= v@); out` |
| `types.rs -1026,784+798,1` | [port, T13, T14, T15] | aec95b92216c2c86a4c9a1ee | `impl Ord for Round { fn cmp(&self, other: &Self) -> cmp::O` → `} // verus!`. Regroup the retained types, fields and threshold operations above. Omit test and formatting code, unused constructors, conversions and external readers as listed in the omission tables |
| `map.rs -1,0+1,239` | [port, T5, T13, T15] | 1e78b197bb7293da93eb55fb | ∅ → `use vstd::prelude::*; use super::types::*; verus! { pub st` |
| `view.rs -1,0+1,41` | [port, T13] | 57b1670c31957b46bbefe9c0 | Verus module, contract checks or verified call boundary |
| `machine.rs -1,0+1,253` | [port, T13] | 195dee9b95ea44c841b657d9 | Verus module, contract checks or verified call boundary |
| `exec_bridge.rs -1,0+1,1236` | [port, T13] | 453fa435e003b5218d5ef1a1 | Verus module, contract checks or verified call boundary |
| `published.rs -1,0+1,3480` | [port, T13] | 0469f3d0574328e6aaeca4cf | Verus module, contract checks or verified call boundary |
| `contracts.rs -1,0+1,1742` | [port, T13] | daa8fb8dda5b4eefd6c85793 | Verus module, contract checks or verified call boundary |
| `votekeeper/tally.rs -1,0+1,324` | [port, T13] | 529a4fc0f88dcaa411ce1710 | Verus module, contract checks or verified call boundary |
| `driver/arrivals.rs -1,0+1,489` | [port, T13] | 8aedb8ccf7fca57137e8c620 | Verus module, contract checks or verified call boundary |
| `driver/claims.rs -1,0+1,831` | [port, T13] | 88ee515b982e15e0ee9ae456 | Verus module, contract checks or verified call boundary |
| `driver/coupling.rs -1,0+1,402` | [port, T13] | b9ed33c9a3d5f466aaaceea0 | Verus module, contract checks or verified call boundary |
| `driver/feed.rs -1,0+1,443` | [port, T13] | 0b1b4c9c06cd7a90f0de2b5c | Verus module, contract checks or verified call boundary |
| `driver/glue.rs -1,0+1,432` | [port, T13] | 022be7c072a6eed4a90ff324 | Verus module, contract checks or verified call boundary |
| `driver/model.rs -1,0+1,191` | [port, T13] | 449f924227c2cc03fddd4322 | Verus module, contract checks or verified call boundary |
| `driver/settled.rs -1,0+1,540` | [port, T13] | 836632e56bf6588b89dc6681 | Verus module, contract checks or verified call boundary |
| `driver/takes.rs -1,0+1,437` | [port, T13] | 33dec7c3948a13cb31082d17 | Verus module, contract checks or verified call boundary |
| `reference.rs -1,0+1,313` | [port, T13] | e99fa263a623af0ea011b3ec | Verus module, contract checks or verified call boundary |
| `memory.rs -1,0+1,577` | [port, T13] | 0b991328bbfbddd21ab87ae1 | Verus module, contract checks or verified call boundary |
| `shown.rs -1,0+1,643` | [port, T13] | d4e3ad0da2471acfb4bbc3be | Verus module, contract checks or verified call boundary |
| `driver/prompt.rs -1,0+1,191` | [port, T13] | b5af07c6e0058e76e817ba75 | Verus module, contract checks or verified call boundary |
| `mod.rs -1,0+1,16` | [port, T13] | 005cbaf37e0e5a7968414483 | Verus module, contract checks or verified call boundary |
| `state_machine/mod.rs -1,0+1,6` | [port, T13] | 8b2bbcb8c8f53cf81fd86997 | Verus module, contract checks or verified call boundary |
| `driver/mod.rs -1,0+1,16` | [port, T13] | 2e02bc64d62d0f1f1b8544bd | Verus module, contract checks or verified call boundary |
| `votekeeper/mod.rs -1,0+1,8` | [port, T13] | d1e6510d0fb4c9c844482bb6 | Verus module, contract checks or verified call boundary |
