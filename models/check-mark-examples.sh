#!/bin/sh
# Run from the repository root with MarkGraph and mathlib on LEAN_PATH.
set -eu
out=${MODEL_OUTPUT:-.build/models/current}/examples
check() {
  dir="$out/$1"
  mkdir -p "$dir"
  python3 -B models/mark_audit.py --lean > "$dir/MarkExample.lean"
  lean -j1 -DwarningAsError=true "$dir/MarkExample.lean" > "$dir/audit.log" ||
    { cat "$dir/audit.log"; exit 1; }
  python3 -B models/axioms.py "$dir/MarkExample.lean" "$dir/audit.log"
}
check permanent <<'JSON'
{"step":[2,3,0,1],"edges":[[0,1],[2,3]],"pair":[0,2]}
JSON
check meeting <<'JSON'
{"step":[0,2,3,1],"edges":[[0,1],[2,3]],"pair":[0,2]}
JSON
# Keep the witness, change the allowed errors. Require rejection of the
# specific finite check, not an arbitrary compiler or dependency failure.
reject() {
  dir="$out/$1"
  sed "$2" "$dir/MarkExample.lean" > "$dir/Changed.lean"
  if lean -j1 -DwarningAsError=true "$dir/Changed.lean" > "$dir/changed.log" 2>&1; then
    echo "unexpectedly accepted a stale $1 certificate" >&2
    exit 1
  fi
  grep -q 'Tactic `decide` proved that the proposition' "$dir/changed.log"
  grep -q '^is false' "$dir/changed.log"
  echo "stale $1 certificate rejected"
}
reject permanent 's/(0,1), (2,3)/(0,1), (2,3), (0,2)/'
reject meeting 's/(0,1), (2,3)/(2,3)/'
