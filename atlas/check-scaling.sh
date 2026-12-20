#!/bin/sh
set -eu
src=atlas/Scaling.lean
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
  sed '/^import /d' atlas/RankSavings.lean atlas/SharedFrame.lean atlas/LineBases.lean atlas/WalshEight.lean atlas/GridFrame.lean atlas/CollectiveBound.lean atlas/FlatWalsh.lean atlas/SpreadBases.lean atlas/FlexibleFrame.lean "$src"
  for m in FlatWalsh SpreadBases FlexibleFrame Scaling; do
    awk -v mod="$m" '/^theorem / { print "#print axioms DeepThought." mod "." $2 }' "atlas/$m.lean"
  done
} | cloud-lean > .build/ScaleBundle.log || { head -65 .build/ScaleBundle.log; exit 1; }
for m in FlatWalsh SpreadBases FlexibleFrame Scaling; do
  grep "'DeepThought.$m\." .build/ScaleBundle.log > ".build/$m.log"
  python3 -B models/axioms.py "atlas/$m.lean" ".build/$m.log"
done
