#!/bin/sh
set -eu
src=atlas/PhaseClearance.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseClearance." $2 }' "$src"
} | cloud-lean > .build/PhaseClearance.log || { cat .build/PhaseClearance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseClearance.log
