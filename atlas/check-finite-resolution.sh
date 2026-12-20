#!/bin/sh
set -eu
src=atlas/FiniteResolution.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import CurvatureTable$/d" atlas/CurvatureCost.lean
  sed "/^import NormalBudget$/d; /^import CurvatureCost$/d" atlas/FullCurvature.lean
  sed "/^import FullCurvature$/d" atlas/ContextAlias.lean
  sed "/^import ContextAlias$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FiniteResolution." $2 }' "$src"
} | cloud-lean > .build/FiniteResolution.log || { cat .build/FiniteResolution.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FiniteResolution.log
