#!/bin/sh
set -eu
src=atlas/CollectiveBound.lean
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
  sed '/^import /d' atlas/SharedFrame.lean atlas/LineBases.lean atlas/WalshEight.lean atlas/GridFrame.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CollectiveBound." $2 }' "$src"
} | cloud-lean > .build/CollectiveBound.log || { cat .build/CollectiveBound.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CollectiveBound.log
