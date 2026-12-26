#!/bin/sh
set -eu
src=atlas/GapShift.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapShift." $2 }' "$src"
} | cloud-lean > .build/GapShift.log || { head -45 .build/GapShift.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapShift.log
