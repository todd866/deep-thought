#!/bin/sh
set -eu
src=atlas/NormalBudget.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.NormalBudget." $2 }' "$src"
} | cloud-lean > .build/NormalBudget.log || { cat .build/NormalBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/NormalBudget.log
