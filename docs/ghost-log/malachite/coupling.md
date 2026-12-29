# Malachite: coupling

Each driver holds one ghost log ([view.rs](../../../src/ports/malachite/view.rs), [claims.rs](../../../src/ports/malachite/driver/claims.rs)). Every rule of the adapted model it follows is one closed segment: the trigger, the message received
if there is one, one `Set` of the state, a `Send` for each output, and the close. A call of `process` closes every segment it opens before it returns:
first the messages the input brings, then the rule the host asks for, then one for each pending input that changes something.

`Machine` ([machine.rs](../../../src/ports/malachite/machine.rs)) is the call boundary. It passes calls on to the driver. The two tracked records contain every `process` input (including refusals) and the concatenated outputs of successful calls.
Errors and the four evidence operations are recorded in `Run`. The theorem assumes `plays`, including `Machine::ok` and the per-call `did` contract.
The verified wrapper establishes these records and preserves the contract. Arbitrary writes through public fields are outside the theorem.

| Obligation | Where it stands |
|---|---|
| StateMatch | `Driver::state_match` and `Driver::state`, part of `held`, kept by every step |
| IOMatch | `Machine::ok`: the records are the projections of the calls just described (`given`, `gave`). `processed`: the outputs returned are exactly what the new rules hand out, in order (`exactly`) |
| LogLegal | `log_ok`: every segment is one legal rule. Kept by `hear`, `note` and the rest of [feed.rs](../../../src/ports/malachite/driver/feed.rs), [takes.rs](../../../src/ports/malachite/driver/takes.rs) |
| Growth | `log_grows` at every call |
| Composition | `theorem_exec_malachite`: `theorem_exec_run` on the logs of the machines and of one node that sends what the faulty validators said, then `theorem_safety` |

## StateMatch, field by field

| Field of the model | From | Relation |
|---|---|---|
| `step`, `locked`, `valid`, `decision`, `timers` | [code] | `round_state` holds them |
| `round` | [replay] | It is `round_state.round` once a validator is the round's proposer. Before the first round the code has round -1, no proposer and the step `Unstarted`, and the log has round 0 |
| `votes` | [replay] | Every vote the keeper stores, and every vote of a stored certificate, is one of these |
| `props` | [replay] | Every stored proposal, with its verdict, is one of these |
| `asked` | [replay] | The code does not remember it. The host's contract rests on it |

After a failed nonmember start the public round can differ from replay. [R1](recovery-paths.md) checks both possible replies. The [host contract](host-contract.md) uses the ghost log for the reply condition and the concrete field for the maximum-round bound.

## Which records change

- `Machine` records every call, including refusals. A refused input leaves the driver's protocol log unchanged.
- For an input that passes `refusal`, [`received` and `new_rules`](../../../src/ports/malachite/driver/claims.rs) record the received proposal, vote or votes from a certificate even when there is no subsequent state machine action.
- Evidence calls change only the kept evidence and appear in the list of calls (`Machine::run`).
- The log can contain two conflicting votes from one validator in one round. [`forgets_nothing`](../../../src/ports/malachite/memory.rs) specifies which vote the keeper counts. A vote arriving in a certificate can replace the first one.

## Input references

`took` and `brings` filter message-bearing inputs by `eligible` with the initial configuration. Only height and, for standalone votes, validator membership matter.
No message comes from a sync request. A missing proposer can still leave received messages. The projections use neither the result nor the mutable state for this filter.

`counted_from_inputs` relates each call boundary to the matching prefix of `given`. Refused inputs occupy positions. Evidence calls consume none.
The [history calculation](../../../src/ports/malachite/memory.rs) takes only the initial height configuration and that input prefix. For each incoming `process` call it predicts three observations.

1. `reject` computes the exact refusal, including the height, validator or missing certificate ID. Refusal preserves the driver.
2. On admission, `select_action` gives the optional state machine input. For a standalone vote, `signal` computes the candidate from the incoming vote, prior eligible votes and configured powers. `unsaid` filters it using the history of announcements. `reports` includes each intermediate announcement when a certificate supplied votes. The prior proposal choice uses `proposals_of`, including validity upgrades.
3. `predict_error` includes a missing or unknown proposer when the selected action requires one. A nonmember named in a new round still changes the projected proposer and concrete round. This input history tracks the fields used for selection. The ghost log records no round start in this case. An admitted vote can still update the tables on error.

[Control replay](../../../src/ports/malachite/reference.rs) projects only the round, step and decision presence needed for selection. `advance` checks those fields against the state machine transition. A step change can generate a new batch of work from the updated message tables. `batch` processes the current batch before the next. `finish` recurses only when the step rank increases. The nested `process` loop proves this increase whenever another batch is pending. No bound on the length of a batch is assumed.

`matches_history` compares both the prior state at every call and the final driver to replay. `counted` compares actual refusals, `amounts_to` on admitted calls, and results against those predictions. The reference functions never take a driver, a keeper, an output or a returned error as an argument. Prior driver snapshots occur on the observed side and in the induction proof. `did` separately checks the entire ordered output sequence against logged rules and all four evidence operations against their call arguments and prior evidence. The history calculation does not reconstruct full output payloads or evidence operations from process inputs.
