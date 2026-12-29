# Tendermint at one height

The specification has not been reviewed by a person.

[`Tendermint/node.rs`](Tendermint/node.rs) defines the rules for a correct validator.
[`dist.rs`](Tendermint/dist.rs) combines the validators through messages, and
[`safety.rs`](Tendermint/safety.rs) proves agreement under the voting power bound.
[`ghost_log.rs`](Tendermint/ghost_log.rs) and [`compose.rs`](Tendermint/compose.rs)
instantiate ReFlex's shared ghost log library. The [harness](../malachite_harness.rs)
loads that library from the surrounding ReFlex checkout.

The [specification notes](../../docs/ghost-log/malachite/spec.md) describe how the
model differs from Algorithm 1, including Malachite's `DecideFromPeer` rule.
The [property map](../../docs/ghost-log/malachite/property-map.md) connects the
model to the driver and records the unproved claim about precommits across rounds.
