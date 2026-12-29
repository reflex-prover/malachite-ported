# Malachite: gate

Run from a reflex checkout with this repository mounted at `cases/malachite-ported`. Each script exits 0 when it passes.

| Script | What it checks | Log in `evidence/` |
|---|---|---|
| `scripts/malachite/check.sh` | No forbidden attribute; ghost logs created only where `surface/ghost-sites.txt` says; the calls in `surface/top.txt` are made; Verus on the whole case; step contracts, StateMatch, ghost fields and I/O boundary; the trusted manifests; `audit-surface.md` is current | `check.log` |
| `scripts/malachite/stated.py`, run by `check.sh` | Checks public function coverage by `contracts.rs`, host declarations and their counterparts, trait implementations, the single reservation site, and the build boundary | `check.log` |
| `scripts/malachite/clauses.py --jobs 2 --evidence FILE` | Tests each postcondition deletion against callers in `contracts.rs`. The undetected deletions must match the listed exceptions | `clauses-run.log` and `clauses.log` |
| `scripts/malachite/negative_controls.py --jobs 12 --evidence FILE` | Each named wrong version (`controls.py`, `wrong_ports.py`) fails with its recorded error. For five of these Verus succeeds and `stated.py` must refuse the change. Each correct alternative must verify | `controls.log` and `negative-controls.txt` |
| `scripts/malachite/diff.sh` | Compares returns and audited views, including both `step()` calls, on paired R1–R13 scenarios, random networks and single drivers. Separate input-based predictions cover proposal evidence and explicit recording results for [F2](findings.md). A wild trial stops on upstream panic | `diff.log` |
| `scripts/malachite/port_diff.sh` | Checks file inventory, function, type and constant declarations, and the tagged token and line ranges in [port-audit.md](port-audit.md) | `port_diff.log` |
| `scripts/malachite/recovery.sh` | Reproduces the lost lock ([F1](findings.md)) on v0.6.0-rc.3. On the pin, checks samples of the test application against the [laws](host-contract.md#what-the-applications-types-must-do-typesrs), runs R1–R13, and runs the calls of [F2 and F3](findings.md) without and with debug assertions. F2 shows both times, F3's panic only with them. Last it shows F2 through the input handler of `core-consensus`. R1–R13 are concrete [examples](recovery-paths.md), with no claim of exhaustive coverage | `recovery.log` |
| `scripts/ci_local.sh lint` (reflex) | Reflex's own lints, with this case mounted | `ci_lint.log` |

The two drivers use the same [scenarios](../../../scripts/malachite/scenarios.rs) before any randomized comparisons.
Each group must complete calls or, for R13, threshold tests. The paired adapter compares the port on every input before returning to the scenario assertions.
This includes the out-of-contract reply for round 0 in R1, start at 1 in R2 and repeated start in R10. A panic here fails the test.
A separate test, `evidence_equality`, runs before R1. It changes only the extension, checks membership, suppression and pair count, then checks the extension upgrade, a different outer signature and two evidence takes. The adapter compares the complete vote payloads independently of Vote equality for storage, reads, outputs and evidence.
The group counts exclude this separate test and randomized trials. Counts of standalone evidence operations measure comparisons, without certifying the host checked the pairs.

## Trust review

**The empty trusted manifest of the port.** ReFlex's [checklist for a finished case](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/autonomous-case-prompt.md) says in item 5 that no review tool may report 0 items, except for the specification's trusted manifest. In this case the port's manifest has 0 items too, and that is accepted.
The item is there to catch a tool that looked at nothing. Here the port trusts nothing: no function in it is `external_body`, assumed or admitted. A trusted item added for the count would only weaken the proof. The exception is for this one count, and both manifest checks stay in `check.sh`.

The gate requires populated sources in both scans. It checks the entire port against an empty list, so even one unlisted trusted item fails. The separate port trust review in `stated.py` requires the 12 [host methods](audit-surface.md) and their 12 independent declarations in `contracts.rs`, by name and Verus mode. A missing declaration or an additional abstract trait method fails. The adapters verify the contracts in both directions. An application still has to implement the [host laws](host-contract.md).
