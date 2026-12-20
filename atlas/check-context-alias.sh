#!/bin/sh
set -eu
src=atlas/ContextAlias.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import CurvatureTable$/d" atlas/CurvatureCost.lean
  sed "/^import NormalBudget$/d; /^import CurvatureCost$/d" atlas/FullCurvature.lean
  sed "/^import FullCurvature$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ContextAlias." $2 }' "$src"
} | cloud-lean > .build/ContextAlias.log || { cat .build/ContextAlias.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ContextAlias.log
