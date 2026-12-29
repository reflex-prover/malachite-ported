#!/usr/bin/env bash
# A pinned upstream tree in third_party/: `malachite` (the port's source) or `malachite-witness` (the release with the
# defect that the recovery witnesses reproduce).
set -euo pipefail
name=${1:-malachite}
cd "$(dirname "$0")/../third_party"
url=$(sed -n 's/^url=//p' "$name.lock")
commit=$(sed -n 's/^commit=//p' "$name.lock")
if [[ ! -d $name/.git ]]; then
    git init -q "$name"
fi
if [[ $(git -C "$name" rev-parse -q --verify HEAD || true) != "$commit" ]]; then
    git -C "$name" fetch -q --depth 1 "$url" "$commit"
    git -C "$name" checkout -q --detach FETCH_HEAD
fi
[[ $(git -C "$name" rev-parse HEAD) == "$commit" ]] || { echo "Not the pinned commit" >&2; exit 1; }
git -C "$name" diff --quiet HEAD -- || { echo "Modified upstream tree" >&2; exit 1; }
echo "$name @ $commit"
