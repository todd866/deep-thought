#!/bin/sh
set -eu
src=atlas/PairBudget.lean
mkdir -p .build
{
  cat atlas/PhaseClearance.lean
  sed "1d" atlas/FivePhase.lean
  sed "1,2d" atlas/TorusPatch.lean
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairBudget." $2 }' "$src"
} | cloud-lean > .build/PairBudget.log || { cat .build/PairBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairBudget.log
