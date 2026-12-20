#!/bin/sh
set -eu
src=atlas/TriangleVote.lean
mkdir -p .build
{
  cat atlas/Turnover.lean
  sed '/^import Turnover$/d' atlas/FiveRepair.lean
  sed '/^import FiveRepair$/d' atlas/CollectiveGap.lean
  sed '/^import CollectiveGap$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TriangleVote." $2 }' "$src"
} | cloud-lean > .build/TriangleVote.log || { cat .build/TriangleVote.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TriangleVote.log
