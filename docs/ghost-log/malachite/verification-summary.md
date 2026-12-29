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

The final checks run on this commit. The commit after it adds their logs, in `evidence/`, and their results here.
