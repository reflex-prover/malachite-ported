#!/usr/bin/env bash
# Check the pinned inventory, declaration rows and exact tagged changes in port-audit.md.
set -euo pipefail
source "$(dirname "$0")/reflex.sh"
cd "$CASE"
scripts/fetch_malachite.sh
python3 -I scripts/malachite/port_diff.py third_party/malachite/code/crates
