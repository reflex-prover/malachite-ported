# Malachite: the specification

**Not reviewed by a person.**

The model in `src/protocol/Tendermint/` adapts Algorithm 1 of Buchman, Kwon and Milosevic, [The latest gossip on BFT consensus](https://arxiv.org/abs/1807.04938), at one
height. It is new, and made so that other Tendermint engines can use it.

| File | What it states |
|---|---|
| `types.rs` | Messages, voting power, `quorum` (more than two thirds) and `one_correct` (more than one third) |
| `node.rs` | One correct process: its state, and a rule for each `upon` clause of the paper |
| `dist.rs` | The system: correct processes, a network that keeps every message, Byzantine validators who send anything in their own name |
| `safety.rs` | The invariant and `theorem_agreement` |
| `ghost_log.rs`, `compose.rs` | The instances of ReFlex's library: one log a process, and their composition into a behavior of `dist.rs` |

## The rules

| Rule | Paper | Guard, beyond the received messages it needs |
|---|---|---|
| `ReceiveVote`, `ReceiveProp` | | The message was sent. A proposal comes with the application's verdict `valid(v)` |
| `StartRound` | L11-L21 | The round was announced and not started yet |
| `ProposeValue` | L18-L19 | The process asked for a value in this round |
| `PrevoteFresh` | L22-L27 | step = propose, no `validRound` in the proposal |
| `PrevoteAgain` | L28-L33 | step = propose, a polka for the value in the earlier round the proposal names |
| `AnyPrevotes`, `AnyPrecommits` | L34-L35, L47-L48 | The corresponding timer bit is currently clear. Prevote requires its own step. Precommit requires any step except Commit |
| `PolkaForValue` | L36-L43 | step is prevote (lock, valid value and precommit) or precommit (valid value) |
| `PolkaForNil` | L44-L46 | step = prevote |
| `Decide` | L49-L54 | Nothing decided; the precommits may be of any round |
| `DecideFromPeer` | none, `source: code` | The driver can decide a supplied value backed by a quorum of precommits without the proposer's proposal or the application's validity verdict. L49 requires both |
| `SkipTo` | L55-L56 | A later round with votes of more than one third. L55 counts messages of any kind |
| `TimeoutPropose`, `TimeoutPrevote` | L57-L64 | Current round, in Propose or Prevote respectively |
| `TimeoutPrecommit` | L65-L67 | Current round, any step except Commit, including Unstarted |

Messages name their height. One of another height can be taken in and counts for nothing.

**What is proved of it** (`theorem_safety`, `theorem_agreement`), with less than a third of the voting power faulty: in every state of every behavior no two
correct processes have decided values with different IDs. Votes from a correct process of the same kind and round are identical. A precommit for a value has a polka in its round. After a precommit,
a prevote for another value has a polka for that one, of the precommit's round or a later one and earlier than the prevote. The lock and the valid value come from polkas. A decision is never replaced, a lock only by one of a later round (`keeps`), and a valid
value only by one of a later round or, with the same id, of its own. That the id is the same is not in `keeps`: it follows from the invariant, since under the fault bound no round has polkas for two values. For the port it is in `never_loses`.

## Choices

- **A decision taken over from a peer** (`DecideFromPeer`, `source: code`). Upstream's [`SyncDecision`](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-driver/src/driver.rs#L741-L767) lets a validator catch up on a value supplied by its host.
  The driver checks for a stored commit certificate for the round and value ID. The model requires the same quorum of precommits for that ID as `Decide`.
  It does not require the proposer's signed proposal, a verdict of `valid(v)`, or proof of what the peer itself decided. The quorum suffices for agreement.
- **Voting power.** The paper discusses voting power and presents Algorithm 1 using the simplification n = 3f + 1. The model uses weighted thresholds. `2f + 1` is more than two thirds of the power, `f + 1` more than a third.
- **`StartRound` in two steps.** The process announces a round, and starts it when its host answers. Between them its step is `Unstarted`. `source: code`: the driver
  asks its host for the round's proposer. Votes and proposals can be received in between, and a decision, a skip and the precommit timer are possible, as in any other step.
- **`getValue()`** is a question to the host and an answer that may come late or never; the propose timer runs meanwhile. In the paper the call returns at once.
- **A proposer that has a valid value starts no propose timer**, since it proposes at once. The paper's proposer has no timer at all; one that asks for a value has one here. `source: code`; the authors' own
  Quint model has it so too ([consensus.qnt](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/specs/consensus/quint/consensus.qnt#L125-L144)).
- **Timers.** The driver can receive any timeout. With a live proposer, only the current round can advance. Propose and Prevote require their own step. A precommit timeout works in any step except Commit.
  No timeout requires a set bit. Without a live proposer a consensus timeout can instead return a proposer error. Rebroadcast and FinalizeHeight are host timers with no driver effect.
  Bits record current scheduling state. A move clears them and `StartRound` resets them even after scheduling between announcement and start. The same kind can be scheduled again (R9).
- **Clause 2a is not proved literally.** The L36 first-occurrence guard is absent. In Prevote, `PolkaForValue` sets lock and valid and precommits.
  In Precommit it can set valid again, even replacing the whole value at the same round and ID. The L22 and L28 lock comparisons use IDs.
  The model assumes neither injective IDs nor a fixed validity verdict. See [clause 2b](property-map.md) for preservation under these modified rules.
- **Retention.** The model records all received votes and proposals. For accepted inputs, `forgets_nothing` specifies the driver's storage by replaying those inputs.
  The first vote per validator, kind and round counts. A certificate can replace a conflicting vote, and a matching vote can supply a missing extension.
  A standalone conflict can only add evidence. The keeper stores at most three distinct pairs per validator until the host takes them. Duplicate pairs compare signed votes in either order. Equality includes the outer signature and ignores the application extension. Standalone comparison also suppresses an incoming vote equal to either side of any pair.
  The driver keeps each distinct proposal message, upgrading its verdict if it ever arrives as valid, and only the last commit certificate per round.

## Assumptions and omissions

- **The assumptions** are those of the [host contract](host-contract.md): signatures hold, `host_ok`, the fault bound, one set of validators and proposers, the default thresholds, and what the application's types do.
- **The application's votes and proposals.** Both vote constructors give a vote without an extension. Two proposals are equal if and only if height, round, value, POL round and proposer are. A copy of a vote keeps its extension, `extend` changes nothing but the extension, and `cmp` on addresses and value IDs agrees with `==`.
  The port has these laws built in, so its theorem does not depend on them. Upstream's driver does the same only for an application that keeps them, and its traits do not state the first two. The [host contract](host-contract.md#what-the-applications-types-must-do-typesrs) says what upstream does otherwise.
- **The thresholds must be exactly `2/3` and `1/3`** (`standard`). Both comparisons are strict. Both `new` and `move_to_height` require these parameters on `Machine` and `Driver`.
  Upstream's host may choose others (`Params::threshold_params`) outside this proof. The arithmetic contract of `ThresholdParam::is_met` covers all `u64` parameters.
- **Standalone arithmetic.** `RoundVotes::combined_weight` adds two vote tallies. It requires `votes_ok` and `2 * total(vals) <= u64::MAX`, stronger than the validator set's ordinary total bound. The driver never calls it. `ThresholdParam::min_expected` requires a positive denominator. Neither condition restricts `is_met`.
- **A skip needs votes.** L55 counts any message of a later round. As in [`votekeeper.qnt`](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/specs/consensus/quint/votekeeper.qnt#L261-L272), the model and driver count the voting power of distinct voters. A proposal alone contributes nothing to a skip. A validator may therefore stay in its round longer.
- **Two quorums in one round.** In the contract of `process` the clause that a call leaves undone only what was undone before it (`leaves`, a part of `prompt`) is for logs in which no round has two thirds of its
  votes for each of two things (`no_split`). The theorem's `nothing_undone` and `catches_up` do not have this condition: there it follows from the fault bound.
- **Safety only.** Nothing says that a height ends, that a timer fires, that a message arrives or that a host answers. `nothing_undone` is about one call: it checks the stored support subject to the guards below.
- **Order.** `nothing_undone` requires an orderly history and a validator as proposer. Each non-refused NewRound must name a member. Other non-refused calls require a proposer already named. Refusals leave the order flag alone.
  A violation of this order need not violate `host_ok`. For calls still meeting that contract, `catches_up` checks the support for outstanding work against the pre-state when the call ends live.
  See [5b](property-map.md) for the exact checks. A decision in another round (L49) needs prior support for that value and round. A skip (L55) needs only prior `busy` for the target round.
  Neither requires that the corresponding action could actually run before the call.
- **First round.** [R2](recovery-paths.md) also tests starting round 1 immediately after storing round 0 messages without a proposer.
  Both implementations are tested outside `host_ok` here. The model still expects round 0. Dropping `in_order` alone does not permit that start.
- **Limits of the rules checked after a call.** Of the proposals for one value in a round the driver looks at the first when votes arrive, so its verdict is the value's (L36, L49), and
  when the polka that a proposal names arrives after it, only the first is prevoted on (L28). A first proposal that names a polka of its own round is a special case (`stray`): a polka for its value
  may start no prevote timer and leave no lock (L34, L36). Upstream's host drops such proposals (handle/proposal.rs:113), except those it replays from its WAL. Other values of the round are
  not affected. For an accepted call with a live pre-state, `timely` in `prompt` requires the precommit timer bit if precommit power newly exceeds two thirds,
  the round stays the same and the result is outside Commit. This includes the interval between announcement and start. `nothing_undone` checks L47 only once the round is started.
- **One height.** `move_to_height` begins another instance; nothing links the values of two heights. That a height is not begun twice is the host's part.
- **Restart is not modeled.** A validator that forgets its votes and votes again counts as faulty.
- **Agreement across validators.** The model compares IDs. The port additionally proves `unique_ids() ==> agree_values(ms)` for full decision values under the [paper](https://arxiv.org/pdf/1807.04938) (pp. 4, 6–7, 10) and [Value API](https://github.com/circlefin/malachite/blob/0a7347f3a73202336459626563dfef1bdf9546d1/code/crates/core-types/src/value.rs#L86-L91) uniqueness law. This is a condition on the application type. Without it, equal IDs may identify distinct bodies. Single-process decision persistence needs no such law.
- **Validity of the decided value:** a decision rests on two thirds of precommits, or on a proposal with the verdict valid and these; that it is a value the
  application would accept is proved nowhere, since a verdict is an input.
- **The verdict may change.** The model takes the verdict that came with a message, so a process may prevote nil for a value once and prevote it later.
- **Vote extensions, signatures** are not in the model. That each is kept with its own vote, and that every signature shown is one that was given for that vote, is `shows_only_given`, `stamped`
  and the contracts. That a signature is good is the host's to check.
- **Evidence** is outside the distributed model. `did` and `shows_only_given` cover provenance. Vote pairs have one address, kind and round and different values.
  The comparison omits height. A host using standalone comparisons must enforce equal heights to interpret these pairs as same-height equivocations.
  The driver checks automatically formed proposal pairs. The provenance exception only tests membership of both proposals in the union of those explicitly recorded, not that they differ. The host must check the pairs it records.
- **Round certificates.** `justifies`, `passport` and `stamped` check support and signatures. Only lists assembled by `of_votes` have pairwise distinct signers.
  `from_commit` and `from_polka` preserve input order and repetitions. Quorum weight counts each address once. The model does not send these certificates.
- **Errors:** which inputs are refused, when a call fails, and with which error, is in the contract (`refusal`, `amounts_to`), not in the model.
- **Round and request.** At entry to `process`, `host_ok` requires `rv(d.round_state.round) < u32::MAX` on the concrete driver. Member starts and value replies use the ghost log replay `s = d.st()`. Even after a failed proposer lookup, a reply for `r` requires an outstanding request exactly when `s.step == Propose && rv(r) == s.round`. A reply admitted by this guard can still return an error without taking a model action. See [R1](recovery-paths.md).
- **Memory.** Verification assumes sufficient memory. The round constructor receives twice the validator count even on a lookup hit. `round_room` in contracts.rs checks an upper bound on the requested count. `stated.py` checks the single explicit reservation site. Neither establishes a capacity lower bound, allocation frequency or a byte bound.
  At most one vote per validator, kind and round counts. Senders can choose many different rounds. The retention rules above give no overall time or memory guarantee.
- **Build configuration.** The port drops eight debug assertions. The comparison assumes debug assertions disabled and the separate Cargo `debug` trace feature off.
- **Proposals of one round from two senders** are excluded by `host_ok`. Upstream's keeper panics on them.
- **Readers.** The contracts and `diff.sh` cover the [audited calls](audit-surface.md) and map bindings. The public representations, map order and omitted readers differ ([port audit](port-audit.md)).
