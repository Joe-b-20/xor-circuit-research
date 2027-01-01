#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --quiet -c SHA256SUMS
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export PYTHONDONTWRITEBYTECODE=1
lake build
lake env lean --tstack=65536 checks/Check.lean
lake env lean --tstack=65536 checks/Use.lean
lake env lean --tstack=65536 checks/Control.lean
lake env lean --tstack=65536 checks/KeyExamples.lean
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 checks/key_sanity.py > "$tmp/key_sanity"
cmp "$tmp/key_sanity" checks/key_sanity.json
python3 checks/projections.py > "$tmp/pairs"
cmp "$tmp/pairs" checks/projections.json
python3 checks/span.py > "$tmp/control"
cmp "$tmp/control" checks/controls.json
python3 checks/sharing.py > "$tmp/sharing"
cmp "$tmp/sharing" checks/sharing.json
python3 checks/bridges.py > "$tmp/bridges"
cmp "$tmp/bridges" checks/bridges.json
python3 checks/blockers.py > "$tmp/blockers"
cmp "$tmp/blockers" checks/blockers.json
python3 checks/extra.py > "$tmp/extra"
cmp "$tmp/extra" checks/extra.json
python3 checks/checkrank.py > "$tmp/checkrank"
cmp "$tmp/checkrank" checks/checkrank.json
python3 checks/twoview.py > "$tmp/twoview"
cmp "$tmp/twoview" checks/twoview.json
python3 checks/strongcuts.py > "$tmp/strongcuts"
cmp "$tmp/strongcuts" checks/strongcuts.json
python3 checks/jointonly.py > "$tmp/jointonly"
cmp "$tmp/jointonly" checks/jointonly.json
python3 checks/strike.py > "$tmp/strike"
cmp "$tmp/strike" checks/strike.json
python3 checks/pairstrike.py > "$tmp/pairstrike"
cmp "$tmp/pairstrike" checks/pairstrike.json
python3 checks/exact_projection.py > "$tmp/exact_projection"
cmp "$tmp/exact_projection" checks/exact_projection.json
python3 checks/forest.py > "$tmp/forest"
cmp "$tmp/forest" checks/forest.json
python3 checks/crossings.py > "$tmp/crossings"
cmp "$tmp/crossings" checks/crossings.json
python3 checks/components.py > "$tmp/components"
cmp "$tmp/components" checks/components.txt
python3 checks/prufer_check.py > "$tmp/prufer"
cmp "$tmp/prufer" checks/prufer.json
python3 checks/path_check.py
python3 checks/physical.py > "$tmp/physical"
cmp "$tmp/physical" checks/physical.json
python3 checks/recheck.py > "$tmp/recheck"
cmp "$tmp/recheck" checks/recheck.json
python3 checks/routing.py > "$tmp/routing"
cmp "$tmp/routing" checks/routing.json
echo "Lean audit and independent checks passed."
