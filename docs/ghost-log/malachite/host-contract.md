# Malachite: host contract

What the port leaves to others. Byzantine validators may send anything in their own name, and messages may be lost, repeated, delayed and reordered. The calls
of different validators interleave in any way.

## How a driver is made

| Call | Contract | In upstream's engine |
|---|---|---|
| `Driver::new`, `Machine::new` | `standard(threshold_params)` requires exactly `quorum = 2/3` and `honest = 1/3`, with those numerators and denominators. A quorum needs strictly more than two thirds of the power. Strictly more than a third guarantees at least one correct voter | `app/src/spawn.rs:100` passes `Default::default()`. The public `Params::threshold_params` (`core-consensus/src/params.rs:45`) allows other settings outside the driver proof |
| `Driver::move_to_height`, `Machine::move_to_height` | The existing thresholds must still satisfy `standard` | The host cannot change them through this call |

## What `process` is given (`host_ok` in [claims.rs](../../../src/ports/malachite/driver/claims.rs))

Let `d` be the driver **before** the call and `s = d.st()` the state obtained by replaying its ghost log. Use this replay for the step, round and outstanding request in the first two rows, even after an error and even without a live proposer. Initially `s` is Unstarted in round 0 with no request. `rv` maps a present round to its number and `Nil` to −1.

| Input | Contract | In upstream's engine (`core-consensus/src`) |
|---|---|---|
| `NewRound(h, r, p)` | `h` must be the current height. For a member `p`, require `s.step == Unstarted`, a present `r` with `rv(r) == s.round`, and `p` the designated proposer for `s.round`. A nonmember may come with any round | handle/driver.rs:253–262, handle/start_height.rs:49–68 |
| `ProposeValue(r, v)` | `(s.step == Propose && rv(r) == s.round) ==> s.asked`. In that step and round there must be an outstanding value request. Otherwise there is no request condition. The value itself is unrestricted | handle/propose.rs:92–124 screens height, round and proposer. The host must also track the request |
| `Proposal(p, validity)` | A proposal of this height has a round, and comes from that round's proposer | handle/proposal.rs:247-268 checks a proposal when it arrives, before it is stored: it feeds those that are complete (:205), and handle/proposed_value.rs:41 the stored ones once their value comes. The round: see below |
| `Vote(v)` | A vote of this height has a round (is not `Round::Nil`) | Not checked by handle/vote.rs. It is the application's codec that has to see to it: see below |
| `CommitCertificate`, `PolkaCertificate` | One of this height has a round, and its signers hold more than two thirds of the voting power | The signers: handle/sync.rs:160-170, handle/liveness.rs:118-138. The round: see below |
| `TimeoutElapsed` | Nothing: any timer, of any round, at any time | |
| `SyncDecision(p)` | `p` is of this height | handle/sync.rs:40-61 |
| Any | Independently of replay, the **concrete** round must satisfy `rv(d.round_state.round) < u32::MAX` at entry | |

The host can track the replayed round from the initial 0 and the driver's round announcements. In Propose, `asked` records a `GetValue` still awaiting the corresponding `ProposeValue` action. A failed proposer lookup starts no round in replay and consumes no request. A failed `NewRound` can still change `d.round()` and the stored proposer. Do not substitute that public round in the implication. The separate [input history calculation](coupling.md#input-references) for error prediction tracks the concrete round.

In [R1](recovery-paths.md), follower 2 starts at 0 under proposer 1 and gets a timer only. Naming nonmember 9 for round 1 returns `ProposerNotFound`. The driver reports Propose at 1, while replay remains in Propose at 0 with `asked == false`. From this prefix a reply for 0 is outside the theorem. A reply for 1 is in scope even without a request. Both probes return the same error at runtime.

The evidence methods on `Machine` require `ok`. Direct driver and reader calls have the invariants in the [entry table](audit-surface.md).
`CompareVote` imposes no matching-height premise. The host must compare votes of one height for a same-height equivocation claim and validate the proposal pairs it records directly.
Certificate membership counts an address only once. The proof permits repeated input signatures, and the lifted round certificate can repeat those addresses.

**The application's codec must supply a round** for votes, proposals and certificates at the driver's height. `core-consensus` does not check this for votes.
Upstream's test codec uses `uint32 round` (`test/proto/consensus.proto`, `sync.proto`, `liveness.proto`), so it cannot produce `Round::Nil`.
The `borsh` and `serde` forms in `core-types` can represent `Round::Nil`. Applications using them must reject that case before handing such messages to the driver.

## Arithmetic for standalone helpers

| Call | What its caller must establish |
|---|---|
| [`RoundVotes::combined_weight`](../../../src/ports/malachite/votekeeper/round_votes.rs) | In addition to `votes_ok`, require `2 * total(vals) <= u64::MAX` in mathematical integers. The same power can contribute once to prevotes and once to precommits for the requested value. A total fitting in `u64` alone is insufficient. The driver does not call this helper. |
| [`ThresholdParam::min_expected`](../../../src/ports/malachite/types.rs) | The denominator must be positive for division. |

Neither restriction applies to `ThresholdParam::is_met`. Its strict cross-product comparison is defined for all `u64` inputs, including a zero denominator.

## What the theorem assumes of the system

| Premise | Says | Provided by |
|---|---|---|
| `Machine::ok` | Each correct validator's driver was made by `new` or `move_to_height` and driven through its own functions with the stated thresholds and `host_ok` inputs | Verus for a verified host. Manual comparison for upstream's |
| P1 `one_at_a_time` | Start ≤ end ≤ next start for calls of one machine | `&mut self` |
| P2 `delivered` | A message taken in is in a faulty validator's name, or a correct validator's call had returned it | Signatures; the host verifies them before it feeds the driver (handle/vote.rs:117, handle/signature.rs) |
| P3 `delivered`, `sent_before` | The sending call finished strictly before the receiving call began, including for votes expanded from certificates | The network |
| `sys_ok` | The faulty validators hold less than a third of the voting power, and no address names two machines | The deployment |
| `plays` | The machines have the same height, validators and proposers | `select_proposer` is a function of the validator set, the height and the round |

`sys_ok` does not require every correct process address or every selected proposer to be a validator. The machines share the ordered validator and power list.

A validator whose host does not keep the first two tables, or who starts a height again without its earlier votes, counts as faulty. The WAL exists for the second: the host
replays its inputs before it goes on.

## What the application's types must do ([types.rs](../../../src/ports/malachite/types.rs))

| Type | Contract | Checked by |
|---|---|---|
| Address, height, value, id, extension, signature (`Leaf`) | `clone` gives an equal value, and `eq` is equality | `diff.sh`, for its types |
| Address and value ID as keys | `cmp` gives `Equal` exactly when `==` holds, as Rust's `Ord` asks. Upstream keeps both in ordered maps and sets, the port compares them with `eq` | `the_applications_laws` |
| `Height::lt`, `Height::zero` | `lt` is some fixed relation; nothing is asked of either | |
| `Value::id` | A function of the value. The separate `unique_ids` law requires equal IDs to imply equal values for all application values | The theorem proves ID agreement and derives full-value agreement under that law. The application must justify the law |
| `ValidatorSet` | No address twice; the total voting power is the sum, and fits in a `u64`; `get_by_address` finds the entry if there is one; there are at most `usize::MAX / 2` validators | `diff.sh`, for its set; `one_validator` for one in Verus |
| `Vote`, `Proposal`, `Validator` | Records whose accessors return what the constructor was given. `new_prevote` makes a prevote and `new_precommit` a precommit. The constructors use only their arguments and have no other effect | `the_applications_laws`, for what votes and proposals return. The last sentence is not tested |
| A new vote | **Both `Context::new_prevote` and `Context::new_precommit` give a vote without an extension** | `the_applications_laws` |
| Equality of proposals | **Two proposal messages are equal if and only if their height, round, value, POL round and proposer are.** The value is the whole value, not its ID. The outer signature is no part of the message | `the_applications_laws` |
| A copied or extended vote | `clone` of a vote, proposal, validator or validator set copies every field, also a vote's extension, whose loss `==` does not show. `Vote::extend` sets the extension, in place of one that is there, and changes nothing else | `the_applications_laws`, for votes and proposals |
| Equality of votes | [Vote equality](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/vote.rs#L20-L35) compares type, height, round, value ID or Nil, and sender. [SignedMessage](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/signed_message.rs#L7-L18) also compares the outer signature. Neither compares the vote extension | `the_applications_laws`. `diff.sh` also compares complete payloads |

`the_applications_laws` in [scenarios.rs](../../../scripts/malachite/scenarios.rs) checks these laws on the application of the tests ([host.rs](../../../scripts/malachite/host.rs)), on samples and through upstream's traits.
It runs before R1 in both `recovery.sh` and `diff.sh`, which fail there if a sample breaks a law. These are tests: a break outside the samples can pass, and they cannot show that a constructor depends on nothing but its arguments and has no other effect. Another application has to check its own types.

**An application that does otherwise.** The port has these laws built in, as records, constructors and comparisons of its own ([T1, T2 and T9](port-audit.md#kinds-of-change)). The theorem about the port does not depend on them. They say for which applications upstream's driver does the same.
Upstream's traits do not state the laws in bold. For an application that breaks one, the results do not carry over to upstream without a comparison of its own:

- **A constructor that adds an extension.** [`new_prevote` and `new_precommit`](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/context.rs#L62-L82) get no extension as an argument, and nothing says that there is none. Upstream returns and keeps the vote with the application's extension, the port one without. Vote equality does not show it.
  A vote rebuilt from a certificate has the extension too, if the certificate supplies none (core-driver/src/mux.rs:216-231, core-types/src/certificate.rs:321-330). In a run with a `new_precommit` that adds one, the driver's own precommit had it at the pin and none in the port.
- **Another equality of proposals.** Upstream's [`Proposal`](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/proposal.rs#L5-L13) only asks that `Eq` looks at what a replay makes again. The proposal keeper decides with it whether a message is stored already (core-driver/src/proposal_keeper.rs:106-114, 129-133). In a run with an equality that ignores the POL round,
  two proposals of one round that differ only there were one proposal at the pin and two in the port. The port also takes them for evidence.
- **A copy that loses the extension.** The vote keeper hands a clone of each vote to the routine that stores it or discards it (core-votekeeper/src/keeper.rs:382). In a run at the pin the stored vote then had no extension. The port's copy keeps it.
- **An order that takes two addresses for one.** The tally holds the voters in an ordered set (core-votekeeper/src/count.rs:35). In a run at the pin the second such validator's prevote was not counted, and a polka was missed. The port compares with `eq` and counts both.

`As` and `Is` in [contracts.rs](../../../src/ports/malachite/contracts.rs) check the host trait contracts. They do not supply ID injectivity. The [Value API](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/value.rs#L86-L91) describes uniqueness, as does the [paper](https://arxiv.org/pdf/1807.04938) (pp. 4, 6–7, 10). The test fixture permits separate body and ID fields, so it cannot establish this extra law. Clause 1c states both conclusions.
The port implements evidence equality directly. Its structural `Leaf` operations preserve all fields, including extensions and their signatures.

Not ported: `core-consensus` and what is above it (effects, signing, the WAL, sync, rebroadcast, evidence reports), the serialization of `core-types`, `Debug`,
traces, logging and metrics.
