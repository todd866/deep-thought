#!/bin/sh
set -eu
src=atlas/DialReturn.lean
mkdir -p .build
{
  cat atlas/DialHistory.lean
  tail -n +2 atlas/DialEvent.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DialReturn." $2 }' "$src"
} | cloud-lean > .build/DialReturn.log || { head -45 .build/DialReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DialReturn.log
