#!/bin/sh
set -eu
src=atlas/PhaseTower.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseTower." $2 }' "$src"
} | cloud-lean > .build/PhaseTower.log || { head -45 .build/PhaseTower.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseTower.log
