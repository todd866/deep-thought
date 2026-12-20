#!/bin/sh
set -eu
src=atlas/PairDistance.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import CurvatureTable$/d" atlas/CurvatureCost.lean
  sed "/^import NormalBudget$/d; /^import CurvatureCost$/d" atlas/FullCurvature.lean
  sed "/^import FullCurvature$/d" atlas/ContextAlias.lean
  sed "/^import ContextAlias$/d" atlas/FiniteResolution.lean
  sed "/^import FiniteResolution$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairDistance." $2 }' "$src"
} | cloud-lean > .build/PairDistance.log || { cat .build/PairDistance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairDistance.log
