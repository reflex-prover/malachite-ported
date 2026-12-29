#!/usr/bin/env bash
# The Verus-compiled port against the pinned upstream driver, on random networks and random inputs. Argument: how many networks.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_malachite.sh
: "${VERUS_BIN:?Set VERUS_BIN to the Verus release binary}"
vdir=$(dirname "$(realpath "$VERUS_BIN")")
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd "$REFLEX" && "$VERUS_BIN" --cfg vstd_hash_wf --crate-name=malachite_port --crate-type=rlib ${DIFF_NO_VERIFY:+--no-verify} --compile \
    "$CASE_REL/src/malachite_harness.rs" -o "$out/libmalachite_port.rlib")
cargo +1.100.1 rustc --locked --manifest-path scripts/malachite/Cargo.toml --bin diff -- \
    -L "dependency=$vdir" --extern "malachite_port=$out/libmalachite_port.rlib" --extern "vstd=$vdir/libvstd.rlib"
"${CARGO_TARGET_DIR:-scripts/malachite/target}/debug/diff" "$@"
