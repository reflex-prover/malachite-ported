# Malachite: the consensus core

- **Implementation:** [Malachite](https://github.com/circlefin/malachite), commit `0a7347f3a73202336459626563dfef1bdf9546d1` (2026-12-08, version 0.9.0).
- **Component:** the crates `core-driver`, `core-votekeeper` and `core-state-machine`, and the part of `core-types` they use (rounds, thresholds,
  votes, proposals, certificates, timeouts).
- **Entry points:** `Driver::process` with each of its eight inputs, `Driver::new` and `Driver::move_to_height`, the four calls about evidence, and
  the [audited readers](audit-surface.md). The public representations and omitted readers are listed in the [port audit](port-audit.md).
- **Host:** `core-consensus`, the engine and the application: they verify signatures and certificates, name each round's proposer, build values, run the
  timers, send what the driver hands out, and write the WAL. See the [host contract](host-contract.md).
- **Specification:** A safety model based on Algorithm 1 of [Tendermint](https://arxiv.org/abs/1807.04938) with weighted voting and Byzantine validators, [spec.md](spec.md). Not
  reviewed by a person.
- Under the [host contract](host-contract.md) and with less than one third of the voting power faulty, `theorem_exec_malachite` proves agreement on decided value IDs and preservation of locks
  at one height. Full-value agreement across validators follows under the separate unique-ID law. It covers the [modified rules](spec.md), including Malachite’s `DecideFromPeer`, repeated valid updates at one ID, delayed value replies and unscheduled timeouts. The [property map](property-map.md) explains why two clauses remain unproved as written, 1b on precommits across rounds and 2a on literal Algorithm 1 lock and valid updates.
- **Results and checks:** [verification-summary.md](verification-summary.md), [gate.md](gate.md).
- **Findings:** [findings.md](findings.md).
