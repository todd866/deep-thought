#!/bin/sh
set -eu
src=atlas/ChordLoss.lean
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
  sed "/^import StrictBudget$/d" atlas/TiltedBudget.lean
  sed "/^import SimplexCost$/d" atlas/RankSavings.lean
  sed "/^import /d" atlas/PairTilt.lean
  sed "/^import /d" atlas/RowBudget.lean
  sed "/^import /d" atlas/OneDirection.lean
  sed "/^import /d" atlas/CapRigidity.lean
  sed "/^import /d" atlas/IndependentCube.lean
  sed "/^import /d" atlas/DominantChannels.lean
  sed "/^import /d" atlas/CorrectionFeatures.lean
  sed "/^import /d" atlas/EconomicalEdge.lean
  sed "/^import /d" atlas/PhaseObstruction.lean
  sed "/^import /d" atlas/PhaseCapacity.lean
  sed "/^import /d" atlas/TorusEncoding.lean
  sed "/^import /d" atlas/BalancedTorus.lean
  sed "/^import /d" atlas/PhaseGain.lean
  sed "/^import /d" atlas/RootProbes.lean
  sed "/^import /d" atlas/RootCoin.lean
  sed "/^import /d" atlas/RootRoute.lean
  sed "/^import /d" atlas/DepthFrontier.lean
  sed "/^import /d" atlas/AdaptiveDepth.lean
  sed "/^import /d" atlas/BiasEdge.lean
  sed "/^import /d" atlas/ManySigns.lean
  sed "/^import /d" atlas/GuardedTorus.lean
  sed "/^import /d" atlas/TightTorus.lean
  sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChordLoss." $2 }' "$src"
} | cloud-lean > .build/ChordLoss.log || { cat .build/ChordLoss.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChordLoss.log
