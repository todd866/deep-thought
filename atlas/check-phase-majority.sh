#!/bin/sh
set -eu
src=atlas/PhaseMajority.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseMajority." $2 }' "$src"
} | cloud-lean > .build/PhaseMajority.log || { cat .build/PhaseMajority.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseMajority.log
