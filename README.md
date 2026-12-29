# Malachite's consensus core, ported for ReFlex

The Malachite case of [ReFlex](https://github.com/reflex-prover/reflex). It has three parts:
- a Verus port of the consensus core (the driver, the vote keeper and the round state machine) of
  [Malachite at 0a7347f3](https://github.com/circlefin/malachite/tree/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates), Circle's Tendermint engine;
- a safety model based on Tendermint's Algorithm 1 with weighted voting and Byzantine validators, and its safety proof;
- the proofs, scripts and evidence.

**What is verified.** At one height, faulty validators must hold less than a third of the voting power. Under the
[host contract](docs/ghost-log/malachite/host-contract.md), calls at different correct validators may interleave in any order.

- Together the calls follow a [variant of Algorithm 1](docs/ghost-log/malachite/spec.md). The model permits delayed or absent value replies, unscheduled timeouts and changing verdicts.
  It counts votes for skips and allows repeated L36 updates of the valid value at the same round and ID.
  Starts are split and proposer timers differ. Malachite's `DecideFromPeer` allows a decision on a matching commit certificate
  without the proposer's proposal or the application's validity verdict.
- The final state draws the step, lock, valid value, decision and timers from each driver's fields. The ghost log supplies the round,
  received votes and proposals, and whether the driver asked for a value. See the [field mapping](docs/ghost-log/malachite/coupling.md).
  The host checks value replies against the replayed round and outstanding request, even after a proposer error changes the visible round. The maximum-round bound uses the concrete round.
- Correct validators agree on the ID of any value they decide. Agreement on full values requires the separate law that IDs uniquely identify values. Each local decision persists in full, even across errors.
- A correct validator's votes of one kind in one round agree. A precommit for a value needs prevotes for it from more than two thirds of the voting
  power in that round. **The same validator can precommit another value in a later round.** [Clause 1b](docs/ghost-log/malachite/property-map.md) explains the lock rule.
- A lock can change only to one from a later round. A valid value can also be updated in its own round if its ID stays the same.
- For inputs it accepts, the driver keeps each distinct proposal and the last commit certificate per round. It counts the first vote per validator, kind and round.
  A certificate can replace a conflicting vote, and a matching vote can supply a missing extension. A standalone conflicting vote can only add evidence,
  capped at three pairs per validator until the host takes it. The vote comparison ignores the extension and compares the outer signature.
- For each process input the proof predicts refusal, action selection on admission and any error from the initial configuration and the incoming history.
- The driver proof requires the default thresholds of `2/3` and `1/3`, both strict. The arithmetic proof covers all `u64` inputs to `ThresholdParam::is_met`.
  Standalone `combined_weight` requires twice the total power to fit in `u64`. `min_expected` requires a positive denominator.

**Two original clauses are unproved as written. Full-value agreement in 1c is conditional.** Clause 1b would forbid different precommits across rounds. Clause 2a would require literal Algorithm 1 lock and valid updates.
The model permits repeated L36 valid updates, compares locks by ID and allows changing verdicts. The [property map](docs/ghost-log/malachite/property-map.md) identifies the narrower results and the additional implementation contracts.

The proof covers safety. It gives no guarantee that a height ends. The port changes one behavior, to fix a small bug in the evidence that upstream's driver makes by itself ([F2](docs/ghost-log/malachite/findings.md)). Another bug, F3, shows in upstream only with debug assertions enabled.
The specification has not been reviewed by a person. [HANDOFF.md](HANDOFF.md) gives the full claim, assumptions and omissions.

Start with the [case documentation](docs/ghost-log/malachite/README.md).

## Verify

This repository is a submodule of reflex at `cases/malachite-ported`. The proofs use ReFlex's framework (`src/protocol/ghost_log_*.rs`) and its
review tools from the reflex checkout around them, so run everything from there. Use the latest stable Verus, installed as reflex's
[`docs/quickstart.md`](https://github.com/reflex-prover/reflex/blob/main/docs/quickstart.md) describes.

```bash
git clone --recurse-submodules https://github.com/reflex-prover/reflex
cd reflex
export VERUS_BIN=/path/to/verus
cases/malachite-ported/scripts/malachite/check.sh
cases/malachite-ported/scripts/malachite/diff.sh
cases/malachite-ported/scripts/malachite/port_diff.sh
cases/malachite-ported/scripts/malachite/recovery.sh
python3 cases/malachite-ported/scripts/malachite/negative_controls.py
python3 cases/malachite-ported/scripts/malachite/clauses.py
```

Reflex's crate and CI do not include this case, so these scripts are its only checks. `check.sh` also runs reflex's ghost-field and I/O-boundary
lints on it.

| Path | What it is |
|---|---|
| `src/ports/malachite/` | The port: code adapted from Malachite, plus its proof glue |
| `src/protocol/Tendermint/` | The specification, its safety proof, and the instances of ReFlex's library |
| `src/malachite_harness.rs` | The crate root for checking this case on its own |
| `scripts/malachite/` | Checks, differential test, negative controls, recovery witnesses |
| `third_party/*.lock` | The pinned upstream commits, fetched by `scripts/fetch_malachite.sh` |
| `docs/ghost-log/malachite/` | Specification, port ledger, host contract, findings, results |

## Licenses

ReFlex's code is under the [MIT license](LICENSE). The files under `src/ports/malachite/` are adapted from Malachite and stay under its license,
Apache-2.0 ([`LICENSE`](src/ports/malachite/LICENSE)).
