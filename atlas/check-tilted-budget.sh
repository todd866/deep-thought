#!/bin/sh
set -eu
src=atlas/TiltedBudget.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import CurvatureTable$/d" atlas/CurvatureCost.lean
  sed "/^import NormalBudget$/d; /^import CurvatureCost$/d" atlas/FullCurvature.lean
  sed "/^import FullCurvature$/d" atlas/ContextAlias.lean
  sed "/^import ContextAlias$/d" atlas/FiniteResolution.lean
  sed "/^import FiniteResolution$/d" atlas/PairDistance.lean
  sed "/^import PairDistance$/d" atlas/SimplexCost.lean
  sed "/^import SimplexCost$/d" atlas/ContextEnergy.lean
  sed "/^import ContextEnergy$/d" atlas/DimensionGap.lean
  sed "/^import DimensionGap$/d" atlas/StrictBudget.lean
  sed "/^import StrictBudget$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TiltedBudget." $2 }' "$src"
} | cloud-lean > .build/TiltedBudget.log || { cat .build/TiltedBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TiltedBudget.log
