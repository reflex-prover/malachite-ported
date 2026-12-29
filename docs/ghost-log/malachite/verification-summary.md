# Malachite verification summary

## What the theorem ensures

[`theorem_exec_malachite`](../../../src/ports/malachite/exec_bridge.rs) covers one height, with one `Machine` per correct validator. Faulty validators hold strictly less than a third of the voting power.
Calls must satisfy the [host contract](host-contract.md) and can interleave across validators. The theorem constructs a behavior of the [model](spec.md).

- Each step is a rule applied by a correct validator or a message in a faulty validator's name. The model adapts Algorithm 1, including split starts, changed proposer timers and `DecideFromPeer` (`source: code`). The model permits delayed or absent value replies, unscheduled timeouts and changing verdicts.
  It counts votes for skips and allows repeated L36 updates of the valid value at the same round and ID.
  The added decision rule uses a commit certificate.
  It requires a quorum of precommits for the supplied value ID, but allows a decision without the proposer's proposal or the application's validity verdict.
- In the final state, `Driver::state` reads step, lock, valid value, decision and timers from fields. The ghost log supplies round, votes, proposals and `asked`.
  The [coupling](coupling.md) equates the rounds when a validator is the proposer and places the stored votes and proposals among those received. There is no field for `asked`.
- The final network is the set of messages that correct drivers returned for broadcast and messages that they accepted under faulty validators' names.

| Guarantee | What the theorem says |
|---|---|
| `agree` | Correct validators agree on decided value IDs. Full-value agreement in 1c follows only with the additional uniqueness law (`unique_ids() ==> agree_values(ms)`). The returned proposal value and round match the decision held. The separate leading output round is not identified with that proposal round. |
| `votes_once`, `on_quorums`, `obeys_lock` | Votes of the same kind by a correct validator in one round are identical. A precommit for a value requires a quorum of prevotes for it in that round. A later prevote for another value requires a quorum for that value in or after the precommit round and before the prevote round. A decision requires a quorum of precommits. |
| `never_loses` | A decision persists across calls, including errors. Only a later round can replace a lock. A valid value can also be updated in the same round if its ID stays the same. |
| `nothing_undone`, `catches_up` | For hosts following `in_order`, the driver acts on the applicable rules for stored messages. Even if that order was broken, when `process` ends with a validator as proposer, the proof checks prior support, including prior `busy` alone for the skip target. Both guarantees have the limits in [clauses 5 and 5b](property-map.md). |
| `shows_only_given` | Stored messages and the signatures used in certificates come from the inputs. Vote pairs conflict on value for one voter, kind and round, with no height test. Lifted certificates can repeat addresses. A pair of proposals that the driver makes by itself conflicts. For recorded ones only the membership of both in the union of explicitly recorded proposals is checked, and the host must check the actual pairs. |
| `forgets_nothing` | The [history calculation](coupling.md#input-references) predicts refusal, action selection after admission and exact errors from the process inputs. It checks each vote tally and includes prior certificate announcements. For accepted inputs the driver retains each distinct proposal, the last commit certificate per round and each validator's first vote per kind and round. A certificate can override a conflicting vote and a matching vote can supply a missing extension. A standalone conflicting vote can only add evidence. The keeper retains at most three distinct pairs per validator until the host takes them. Signed votes compare equal regardless of extension if the vote fields and outer signature match. |

**Clauses 1b and 2a are not proved as written.** The modified L36 rule permits repeated updates of the full valid value at one round and ID. L22 and L28 compare IDs. Neither injectivity nor fixed verdicts are assumed. Algorithm 1 permits a validator to precommit another value in a later round. The [property map](property-map.md) distinguishes that claim from the three voting guarantees above.

## Scope and checks on the statement

- [`Machine`](../../../src/ports/malachite/machine.rs) passes calls to the driver and records them. `one_validator` in [contracts.rs](../../../src/ports/malachite/contracts.rs) satisfies the premises with a concrete host. `plays` imports the verified call contract. The [map](property-map.md) identifies the code-derived policies for clauses 4–8.
- `theorem_stated` calls the theorem with its premises and conclusions written out. [published.rs](../../../src/ports/malachite/published.rs) restates the definitions listed in the property map.
  [Two scripts](gate.md) check public call coverage and measure sensitivity to postcondition deletions. Neither proves full contract equivalence.
- The arithmetic proof for `ThresholdParam::is_met` covers all `u64` inputs. The driver proof requires the default parameters `2/3` and `1/3`, both strict.
  Both `Machine` and `Driver` require `standard` at `new` and `move_to_height`.
  The standalone `combined_weight` helper requires twice the total power to fit in `u64`. The driver never calls it. `min_expected` requires a positive denominator. Neither restriction limits `is_met`.
- The [assumptions and omissions](spec.md#assumptions-and-omissions) include safety only, a new instance on restart, agreement on IDs and host checks of signatures.
  At entry to `process` the concrete driver's round must be below `u32::MAX`. The value-reply condition uses the replayed round and outstanding request even after a failed proposer lookup. See [R1](recovery-paths.md).
- The trusted manifests are empty. The proof relies on Verus and its library, the Rust compiler, ReFlex's framework and the host contract.

## Results

All checks exited 0 on 2026-12-29 with Verus `0.2026.12.27.fb52791` and Rust `1.100.1`. The [gate](gate.md) lists the commands.

| Check | Result |
|---|---|
| [`check.sh`](evidence/check.log) | 1,285 verified, 0 errors, 5 warnings. The review index covers 463 items, with 266 roots, including 40 entry points and 12 host methods. The callers in `contracts.rs` cover 201 of 201 public functions. Both trusted manifests were checked and contain zero items. |
| [`clauses.py`](evidence/clauses-run.log) | The callers detected 312 of 335 individual postcondition deletions. The [report](evidence/clauses.log) lists the 23 missed deletions. The test does not establish whether those clauses follow from other guarantees. |
| [`negative_controls.py`](evidence/controls.log) | Verus rejected 388 changes with the [expected errors](evidence/negative-controls.txt). Five other changes verified and failed `stated.py`. The 393 include 116 variants of the 107 wrong ports from four reviews. Two correct alternatives verified, a fix of F1 and one of F2. |
| [`diff.sh`](evidence/diff.log) | Signed-vote equality and full extension retention, the host contract's laws on samples from the test application, paired checks in each of R1–R13, then 40,000 networks, 3,951,344 process calls and 23,764 Decide outputs. The two implementations produced the separately predicted proposal evidence and recording results. See the counts below. |
| [`port_diff.sh`](evidence/port_diff.log) | The [ledger](port-audit.md) covers 976 token changes and 569 source ranges. For functions, 83 matched, 135 changed, 40 were unique to the port and 78 were omitted. For types and constants the respective counts were 58, 6, 5 and 24. The inventory includes 28 upstream files compared and 24 explicitly excluded. |
| [`recovery.sh`](evidence/recovery.log) | Reproduced [F1](findings.md) on the old release. On unmodified upstream at the pin, checked the host contract's laws on samples from the test application and ran the 13 regression groups. Reproduced F2 by calls of the driver, with and without debug assertions, and through the input handler of `core-consensus`. Reproduced F3's panic with debug assertions, by one certificate and by two in a row. Without them the calls returned and the tallies were right. |
| [`ci_local.sh lint`](evidence/ci_lint.log) | ReFlex lint passed. |

The separate evidence regression checks both insertion paths and two takes. The deterministic suite completed 152 process calls across R1–R12 and 18 threshold cases in R13 in each run. From the same failed proposer lookup in R1, both drivers returned the same error for a round-1 reply within the contract and a round-0 probe outside it. The suite also includes a precommit timeout from Propose with only the propose bit set, and a proposal after Decide that increases the proposal count from one to two. Each paired call checked both step accessors and the scheduling bits independently of round-state equality. The random counts below exclude those groups. The random driver checks also recorded 33,199 moves to a new height and 186,123 paired takes of vote and proposal evidence.

The [gate](gate.md#trust-review) says why the port's trusted manifest may be empty. The scans covered 41 nonempty port files and seven nonempty model files. The port trust review also checked 12 host methods and the corresponding independent declarations.

### Observed differences

On the networks the proposal evidence maps differed after **9,143** process calls. That is [F2](findings.md). After **67,003** calls upstream held some pair of two equal proposals. These include calls with equal maps: the test also records such pairs itself, through the call for evidence that the host finds, and there both drivers keep them. The fix of F2 does not cover those: the host must check the pairs it records.
The explicit proposal recording results differed on **6 of 9,858** calls. An unequal map can persist through many calls. These counts measure observations, not distinct causes.
The comparison uses the complete maps, including key counts and ordered pairs, and checks each implementation against its own prediction from the inputs.

The separate 160,000 trials on single drivers permit calls outside the host contract. They completed 5,177,110 calls, with unequal maps after 37,712 calls, and such a pair in upstream after the same number.
Upstream assertions ended 18,029 trials early. The test also ran 800,000 threshold trials.

### Identifying the inputs

The [logs](evidence/) record the run on the first commit of this repository, before these results and the logs were added.
Local paths and hostnames are masked. The revision lines give the Git tree IDs of the tested directories in place of commit IDs.
Run `git rev-parse HEAD:src HEAD:scripts HEAD:third_party` in the case, and `git rev-parse HEAD:src HEAD:scripts` in ReFlex to compare them.
The case's [audit surface](audit-surface.md) and [port ledger](port-audit.md) are also unchanged from that run.
