#!/bin/sh
set -eu
src=atlas/Tolerance.lean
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
  sed '/^import /d' atlas/RankSavings.lean atlas/SharedFrame.lean atlas/LineBases.lean atlas/WalshEight.lean atlas/GridFrame.lean atlas/CollectiveBound.lean atlas/FlatWalsh.lean atlas/SpreadBases.lean atlas/FlexibleFrame.lean atlas/Scaling.lean atlas/UniformScaling.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Tolerance." $2 }' "$src"
} | cloud-lean > .build/Tolerance.log || { cat .build/Tolerance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Tolerance.log
