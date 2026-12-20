#!/bin/sh
set -eu
src=atlas/FullCurvature.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import CurvatureTable$/d" atlas/CurvatureCost.lean
  sed "/^import NormalBudget$/d; /^import CurvatureCost$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FullCurvature." $2 }' "$src"
} | cloud-lean > .build/FullCurvature.log || { cat .build/FullCurvature.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FullCurvature.log
