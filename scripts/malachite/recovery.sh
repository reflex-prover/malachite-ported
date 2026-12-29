#!/usr/bin/env bash
# Witnesses on unmodified upstream, independent of the Verus port: the lost lock (F1) on the release that had it, what the
# pinned driver does on each group of error and recovery paths, and F2 and F3 on the pin, without and with debug assertions.
# The last run shows F2 through the input handler of core-consensus.
set -euo pipefail
cd "$(dirname "$0")/../.."
scripts/fetch_malachite.sh malachite-witness
cargo +1.100.1 run --locked --manifest-path scripts/malachite/witness/Cargo.toml --target-dir "${CARGO_TARGET_DIR:-scripts/malachite/target}/witness"
scripts/fetch_malachite.sh
cargo +1.100.1 run --locked --manifest-path scripts/malachite/Cargo.toml --target-dir "${CARGO_TARGET_DIR:-scripts/malachite/target}" --bin recovery
pin() { cargo +1.100.1 run --locked --manifest-path scripts/malachite/Cargo.toml --target-dir "${CARGO_TARGET_DIR:-scripts/malachite/target}" --bin findings "$@"; }
pin -- release
pin --profile asserts -- debug
cargo +1.100.1 run --locked --manifest-path scripts/malachite/handler/Cargo.toml --target-dir "${CARGO_TARGET_DIR:-scripts/malachite/target}/handler"
