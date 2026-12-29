The specification has not been reviewed by a person.

# Malachite consensus core

## Claim

Under the [host contract](docs/ghost-log/malachite/host-contract.md), Verus accepts the port and rejects 388 named controls. Five more wrong versions verify but fail `stated.py`, a check in `check.sh`.

The port is Malachite's driver, vote keeper and round state machine at `0a7347f3`. For any calls that the hosts of the correct validators make within that contract, in any interleaving, with less than a third
of the voting power faulty, the drivers together refine a safety model based on Algorithm 1 at one height.
The model permits delayed or absent value replies, unscheduled timeouts and changing verdicts.
It counts votes for skips and allows repeated L36 updates of the valid value at the same round and ID.
The three code-derived rules below also affect which traces the model admits. The [property map](docs/ghost-log/malachite/property-map.md) has the clauses, with the proving conjuncts. Two original clauses remain unproved. Full-value agreement in 1c is conditional.

**Value replies after a proposer error.** Let `s = d.st()` be the ghost log replay before the call. For `ProposeValue(r, v)`, the exact request condition is `(s.step == Propose && rv(r) == s.round) ==> s.asked`. It requires an outstanding request in that step and round even without a live proposer. Separately every `process` call requires `rv(d.round_state.round) < u32::MAX` on the concrete driver.
In [R1](docs/ghost-log/malachite/recovery-paths.md), a nonmember start leaves replay in Propose at 0 without a request while the driver reports round 1. A reply for 0 is outside the proof. A reply for 1 meets the contract. Both return the same error.

**Clause 1b, “never precommits two values at one height”, is `not proved`.** Algorithm 1 permits a correct process to precommit another value in a later round (L36–L43).
The proof excludes conflicting precommits in one round. A precommit for a value requires a polka for it, meaning prevotes from more than two thirds of the voting power in that round.
A later prevote for another value requires a polka for that value in or after the precommit round and before the prevote round. Correct validators agree on decided value IDs across all rounds of the height.

**Clause 1c gives full-value agreement only under the extra law `unique_ids`.** The [paper](https://arxiv.org/pdf/1807.04938) (pp. 4, 6–7, 10) and the pinned [Value API](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/value.rs#L86-L91) require that equal IDs identify equal values.
The theorem proves `unique_ids() ==> agree_values(ms)` alongside `agree(ms)` under its original premises. It does not establish uniqueness for an application.
Without that law the cross-validator result is ID equality only. Within one validator, every announced decision has exactly the retained proposal value and proposal round, even without the extra law.

**Clause 2a, literal Algorithm 1 lock and valid updates, is also `not proved`.** In Prevote, L36 sets both fields and casts a precommit.
The model omits the first-occurrence guard. In Precommit a repeat can replace the full valid value at the same ID and round.
L22 and L28 compare locks by ID. The base model requires neither injective IDs nor fixed validity verdicts. Clause 2b still preserves the lock until a later round and the valid value up to ID within its round.

- **Shape.** Several nodes, no interleaving within a node, no restart. Calls at different validators can interleave.
- The model has three clauses marked `source: code`. First, `DecideFromPeer` (upstream's `SyncDecision`) permits a decision on a matching commit certificate without the proposer's proposal or a validity verdict.
  L49 requires both. Agreement still follows from the quorum of precommits. Second, a round starts in two steps while the driver asks its host for the proposer. Votes and proposals can arrive in between.
  Third, a proposer starts a propose timer if it asks the host for a value and skips the timer if it already has a valid value.
- Additional clauses 4–8 use `source: code` for the exact projections, outstanding work, errors, keeper and evidence policies. These are implementation contracts. `plays` imports `Machine::ok`, including the verified per-call contract. Direct writes through public fields are outside the theorem.
- The port changes one behavior, to fix [F2](docs/ghost-log/malachite/findings.md): the driver does not by itself make evidence of one proposal twice. A pair that the host records through `record_proposal_evidence` is kept as given, as upstream keeps it, unless the pair is there already or the validator has three. The host must check it.
- The proof relies on the host contract, Verus and its library, ReFlex and the Rust compiler. The [gate](docs/ghost-log/malachite/gate.md#trust-review) says why the port's trusted manifest may be empty. Both source scans found zero trusted items. The port review separately checks 12 host methods against their independent declarations.

## Assumptions and omissions

The [specification](docs/ghost-log/malachite/spec.md#assumptions-and-omissions) and [host contract](docs/ghost-log/malachite/host-contract.md) give the full conditions.

- Safety only. Nothing says that a height ends. `nothing_undone` covers the stored messages after a call when the proposer is present and the history is orderly. Each non-refused NewRound must name a member and other non-refused inputs require a proposer already named.
  [Clauses 5 and 5b](docs/ghost-log/malachite/property-map.md) list the exceptions for proposals, verdicts and timers. Skipping to a later round counts votes only, while L55 counts any message.
- Even after an order violation, `catches_up` compares pending work to earlier stored support for calls ending live. The host must still meet `host_ok`.
  Another round's decision requires prior support for that round and value. A skip requires only prior `busy` for its target. Neither requires prior enablement.
  Leaving Propose does not identify a particular stored proposal. The first start at round 1 in R2 is outside the theorem.
- Quorums count distinct addresses. Locally assembled `of_votes` lists have unique signers. Lifting input certificates preserves duplicate signatures.
  Standalone vote comparisons do not test equal heights. The host must do so to infer same-height equivocation and must check proposal pairs it records directly.
- `new` and `move_to_height` on both `Machine` and `Driver` require `standard(threshold_params)`, exactly `2/3` and `1/3` with strict comparisons. Upstream's `Params::threshold_params` lets a host choose other fractions outside this driver proof.
- `RoundVotes::combined_weight` requires `votes_ok` and `2 * total(vals) <= u64::MAX` because both vote types can count the same power. The driver never calls it. `ThresholdParam::min_expected` requires a positive denominator. Neither restriction applies to `ThresholdParam::is_met`.
- `forgets_nothing` describes retention of accepted inputs. The driver keeps each distinct proposal, the last commit certificate per round and the first vote per validator, kind and round. A certificate can override a conflicting vote, and a matching vote can supply a missing extension.
  A conflicting vote received on its own can add evidence, up to three pairs per validator until the host takes them. Both duplicate searches use the [Vote equality](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/vote.rs#L20-L35) law and the outer signature.
  An extension-only difference never makes a new pair. Stored and returned payloads retain the actual extension and its signature.
- `counted_from_inputs` checks the [input history](docs/ghost-log/malachite/coupling.md#input-references) at every call. For all eight process inputs it predicts refusal, the selected state machine input if admitted, and the exact error or success. It also checks prior announcement suppression, including votes supplied through certificates. The separate transition and output guarantees still apply.
- The step, lock, valid value, decision and timers in the final state come from driver fields. The ghost log supplies round, votes, proposals and `asked`.
  The [coupling](docs/ghost-log/malachite/coupling.md) relates the first three of these to fields. There is no driver field for `asked`.
- The application must ensure that votes, proposals and certificates of this height have a round. Upstream's `core-consensus` does not check this for votes.
- All machines use the same height, validators and proposer schedule. A received message in a correct validator's name must come from a call completed strictly before the receiving call began.
  The host checks signatures and certificate quorums and satisfies the application type contracts. `NewRound` must name this height. A member must be the designated proposer for a present round matching the replayed Unstarted round, initially zero. A nonmember may be named for any round.
- **The application's votes and proposals.** Both vote constructors give a vote without an extension. Two proposals are equal if and only if height, round, value, POL round and proposer are.
  A copy of a vote keeps its extension, `extend` changes only the extension, and `cmp` on addresses and value IDs agrees with `==`. The port has these laws built in. Upstream's traits do not state the first two.
  For an application that does otherwise the results do not carry over to upstream: it can return an extension where the port has none, or keep one proposal where the port keeps two ([host contract](docs/ghost-log/malachite/host-contract.md#what-the-applications-types-must-do-typesrs)).
- A validator that restarts without replaying its WAL counts as faulty.
- The proof assumes sufficient memory. The constructor argument for a round's votes is bounded above by twice the validator count. The proof gives no capacity lower bound or bound on allocation frequency. Senders choose the rounds, and the proof gives no total memory bound.
- [`stated.py`](scripts/malachite/stated.py) checks that independent callers cover public executable functions, checks where the port reserves memory and rejects code outside `verus!` or conditional on the build.
- The comparison assumes debug assertions disabled and the independent Cargo `debug` trace feature off. The port drops eight `debug_assert`s.
- The host contract records a manual comparison with upstream's engine. The proof does not cover the engine.

## Controls

`scripts/malachite/negative_controls.py` changes a copy of the case and runs Verus. [controls.py](scripts/malachite/controls.py) names the changes, and [expected.json](scripts/malachite/expected.json) lists the required errors.
The [verification summary](docs/ghost-log/malachite/verification-summary.md#results) links the evidence for each run.

- The 393 rejected versions include upstream's code before its fix of F1 and its code for F2, wrong steps in each part of the port, a premise, a record or a call left out, definitions weakened together with the code, and `assert(false)` at the end of the theorem and all 40 audited methods. Three controls cover reachable early returns.
  5 of them verify, and `stated.py` refuses them.
- 116 of the 393 are the wrong ports of the four reviews, covering 107 ports, some in two or three versions.
- 2 other right versions are accepted, a fix of F1 and one of F2, so the claim does not depend on how the code is written there.
- `clauses.py` tests individual postcondition deletions and reports those that callers do not detect. It proves no implication between clauses and does not test all preconditions.

## How far the specification was tested

- `diff.sh` runs the port and unmodified upstream side by side, on shared R1–R13 regressions, random networks and random calls outside the host contract. Standalone evidence comparisons need not satisfy the additional checks for interpreting them as equivocations.
- Four fresh readers wrote 107 wrong ports. Verus accepted 9 of 30, 6 of 24, 8 of 27 and 3 of 26. Each gap was closed from the contract ([spec-changes.md](docs/ghost-log/malachite/spec-changes.md)), and all 107 are controls.
  **All four rounds found gaps. No independent reviewer wrote new wrong ports after round 4.** The author's subsequent checks cover decisions when a round starts, the precondition on space for votes,
  the added checks in `stated.py`, preservation of the valid value's ID within a round (`never_loses`), and the comparison of types and constants in `port_diff.sh`, and subsequently the restored certificate helpers, timer and map checks, end controls, hunk coverage and differential evidence.
- An independent check examined an earlier revision. It identified overstatements about message retention and the origin of state fields, the missing threshold premise and the missing source for `DecideFromPeer`.
  A second check identified overstatements about the differential counts, signer uniqueness, independent contract checks, vote height and host order.
  A third check identified the missing qualification on 2a, narrower recovery guards, an unpaired reader, gaps in input references and view checks, and ledger errors.
  A fourth check found the extension equality mismatch, distinguished ID and full-value agreement, and identified state-dependent reference checks.
  Twelve new author controls cover vote comparison, identifier uniqueness and history replay. The check also led to a separate equation for `Run::ok` and restoration of eager construction when looking up a round.
  The fifth check distinguished replayed and concrete rounds after a failed lookup, found a missing equation for `proposed_twice` and identified the standalone weight bound. The updated suite includes both R1 replies and six more controls for the host guard, proposal and vote evidence, certificate conversions and vote stamps.
  The sixth check found nothing wrong with the theorem. It found two laws for the application that the host contract did not state, on the extension of a new vote and on the equality of proposals. Both are stated now, with two more, and the test application is checked against them on samples.
  The seventh check found nothing wrong with the theorem or the controls. It corrected the accounts of F2 and F3 (which changes of a verdict reach the driver, and that two certificates can cause the panic together), the scope of the fix of F2, and a gap in the test of `extend`.
  The corrected accounts and additional checks are in the [property map](docs/ghost-log/malachite/property-map.md) and [gate](docs/ghost-log/malachite/gate.md).

## Findings

[findings.md](docs/ghost-log/malachite/findings.md) describes all three in full. `recovery.sh` reproduces each on unmodified upstream.

- **F1** is public and fixed at the pin: in v0.6.0-rc.3, `NewRound` with a proposer who is no validator loses the lock.
- **F2** is in the pin. If a proposer sent two proposals for a round, and the application then changes its verdict on the first one, the driver offers evidence made of the first proposal twice. It is kept unless that pair is there already or the validator has three. `core-consensus` can pass on a change in either direction. The port has a fix.
- **F3** is in the pin, in builds with debug assertions only. A certificate that replaces the vote of a validator with voting power 0 panics the vote keeper if an earlier replacement, by the same certificate or a previous one, has removed the old value's entry from the tally. Without debug assertions the result is right, as in the port.
- We take F2 and F3 for ordinary bugs: we know of no attack that uses them to do serious harm to someone else. We reported neither. Upstream takes security reports through its [bug bounty program](https://github.com/circlefin/malachite/blob/main/SECURITY.md).

## Decisions a reviewer may want to change

- The two unproved clauses are 1b and 2a. Clause 1c counts as conditional on unique IDs for full values. No unconditional cross-validator equality of payloads is claimed.
- The model uses the paper’s voting-power interpretation of its simplified counts. `2f + 1` is more than two thirds of the power, `f + 1` more than a third.
- One height is one instance. Nothing links the values of two heights.
- The application's verdict on a value is an input that may change, not a function of the value.
- `catches_up` keeps the two exceptions above, as upstream's code has them. The alternative is to change the port, so that a round's start also looks at the decisions of other rounds.
- The maps are verified vectors in place of `BTreeMap`. Decisions and compared bindings are independent of physical map order. Rust readers can observe insertion and swap removal through public vectors. The APIs differ and lookups take longer.
- `votes_mut` is replaced by the one call that upstream's engine makes through it.

## Not applicable from the control list

No restart, durable write or ticket is in scope. There is no durable prefix, send-before-write or double redemption to test.

## License files

`src/ports/malachite/LICENSE` (Apache-2.0, copied from upstream) and `LICENSE` (MIT, ReFlex's code).
