# Malachite: recovery paths

These groups cover refused, missing, late and repeated inputs. The table describes the cases in [scenarios.rs](../../../scripts/malachite/scenarios.rs) on the pin `0a7347f3`.
[recovery.rs](../../../scripts/malachite/recovery.rs) runs them on unmodified upstream. [diff.rs](../../../scripts/malachite/diff.rs) runs them on both implementations, including the exceptional starts in R2 and R10.
These are regression tests. The [property map](property-map.md) gives the quantified claims and guards.
`recovery.sh` also runs the lost lock ([F1](findings.md)) on unmodified v0.6.0-rc.3. It shows [F2 and F3](findings.md) on the unmodified pin with [findings.rs](../../../scripts/malachite/findings.rs), once without debug assertions and once with them, where only the second shows F3's panic. [verdicts.rs](../../../scripts/malachite/handler/verdicts.rs) shows F2 through `core-consensus`.
Before the groups, both programs check the [host contract's laws](host-contract.md#what-the-applications-types-must-do-typesrs) on samples from the application of the tests.

| Group | Paths | Behavior on upstream | In the port |
|---|---|---|---|
| R1 a proposer who is no validator | driver.rs:250, 777 | An error. The round is set, the lock, the valid value and the step stay, and the call can be made again | Same; `never_loses` covers it |
| R1 replies after that error | driver.rs:245–256, 488–519, 770–780 | Follower 2 starts round 0 under proposer 1 with a propose timer and no value request. `NewRound(H, 1, 9)` returns `ProposerNotFound(9)`, leaving Propose at visible round 1. From separate copies of this prefix, `ProposeValue(1, 7)` and `ProposeValue(0, 7)` both return the same error and leave the driver unchanged | The same runtime results. Replay stays in Propose at 0 with `asked == false`. The round-1 reply meets `host_ok`. The round-0 call is an out-of-contract probe only |
| R2 input before the first round | driver.rs:254, 445–461, 521–563 and mux.rs:95 | A proposal and a vote can wait in storage. The propose timeout and commit certificate here return `NoProposer`. The certificate still supplies support. Starting round 0 finds the decision. Starting round 1 first misses it until the certificate arrives again | Same. That initial start at 1 is outside `host_ok`, even without `in_order` |
| R3 input of another height | driver.rs:445, 470, 521, 540 | An error, and nothing changes | Same |
| R4 votes that do not count | driver.rs:551 and keeper.rs:135, 141, 331, 377, 398 | A nonmember causes an error. A repeat counts once. A standalone conflict does not replace the counted vote. A certificate can override it. Duplicate evidence pairs are suppressed and the cap is three per validator | Same |
| R5 two proposals in a round | proposal_keeper.rs:165-185 | Both are kept, with evidence. At most one prevote is cast | Same |
| R6 a value the application calls invalid | mux.rs:106–122, 225, 347 | In Propose a fresh invalid proposal brings a nil prevote. A polka for it schedules the prevote timer without a lock. An invalid proposal naming an earlier polka can wait when that polka is missing. The propose timeout then brings a nil prevote | Same |
| R7 a certificate without its proposal | mux.rs:281–286, 318 and driver.rs:755 | In Propose the current commit certificate schedules the precommit timer. A valid proposal then yields Decide. A current polka certificate alone returns nothing here. With the proposal the driver prevotes and precommits. Either future certificate causes a skip in these cases. SyncDecision fails without the matching commit certificate and succeeds with it | Same |
| R8 a round skipped | keeper.rs:415-440; driver.rs:575-590, 687 | The lock and the valid value go along, with a certificate for entering the round | Same |
| R9 timers | driver.rs:705–727, state.rs:56 and state_machine.rs:214, 227–229, 246 | With a live proposer the round must match. Propose and Prevote require their own step. Precommit advances to the next round from Unstarted, Propose (only the propose bit set), Prevote or Precommit, even unscheduled. See R11 for Commit. StartRound resets bits and may schedule again. Rebroadcast and FinalizeHeight have no effect | Same |
| R10 a round begun again | driver.rs:390, 410 | After the round-0 nil votes and advance to 1, repeating the start of 0 and delivering a fresh proposal sends no conflicting prevote. The last prevote remains nil | Same. This repeated member start is outside `host_ok` |
| R11 after the decision | state_machine.rs:214 and driver.rs:445–483, 521–563 | For the tested proposal, commit certificate, vote, value reply, precommit timeout and polka certificate, outputs are empty. Round, step (Commit), lock, valid value, decision and timer bits stay fixed. Timer bits are checked separately from State equality. The proposal count rises from one to two with evidence, and the vote keeper stores a certificate and another vote | Same. This test does not cover a new round request |
| R12 an answer that is late | state_machine.rs:246 | A value for a round or step that is over is dropped. A valid value of an earlier round is proposed again without asking | Same |
| R13 the limits of the thresholds | threshold.rs:71-104 | Exact up to `u64::MAX` | Same, proved |

The paired calls observe the public states and errors. The proof in [`apply_new_round`](../../../src/ports/malachite/driver/driver.rs) checks the replay state and both reply guards for every value after the R1 lookup. The [host contract](host-contract.md) distinguishes the replayed round from the concrete maximum-round bound.

`diff.rs::evidence_equality` supplements R4 for keeper.rs:535–566 and evidence.rs:54–81. On both implementations a repeated conflict with only a new extension is already present, records no new evidence and leaves one pair for the first take. A different outer signature remains distinguishable. The paired checks also inspect the original payload and a later extension upgrade. This test is separate from the standalone R1–R13 counts.

Within the [host contract](host-contract.md), [clause 6](property-map.md) checks the call results, including the error cases in R1–R4 and R7. The modified rules and first-action checks (2a, 5b and 6) constrain votes, timers and decisions in R2 and R5–R12.
Clause 2b covers preservation, 7 and 8 cover provenance and retention, and 3 covers the R13 arithmetic. The exceptional starts identified above are regression tests only.

Paths that a host that keeps its contract cannot reach, proved in the port: the panics at driver.rs:593 and 614, the assertions at driver.rs:333, mux.rs:91, 186, 259 and 301, proposal_keeper.rs:118, state_machine.rs:347, 385 and 386,
and the overflow checks in value_weights.rs.
