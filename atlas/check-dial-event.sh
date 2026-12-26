#!/bin/sh
set -eu
src=atlas/DialEvent.lean
mkdir -p .build
{
  cat atlas/DialHistory.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DialEvent." $2 }' "$src"
} | cloud-lean > .build/DialEvent.log || { head -45 .build/DialEvent.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DialEvent.log
