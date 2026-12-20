#!/bin/sh
set -eu
src=atlas/CollectiveGap.lean
mkdir -p .build
{
  cat atlas/Turnover.lean
  sed '/^import Turnover$/d' atlas/FiveRepair.lean
  sed '/^import FiveRepair$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CollectiveGap." $2 }' "$src"
} | cloud-lean > .build/CollectiveGap.log || { cat .build/CollectiveGap.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CollectiveGap.log
