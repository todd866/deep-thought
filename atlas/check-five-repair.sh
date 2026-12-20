#!/bin/sh
set -eu
src=atlas/FiveRepair.lean
mkdir -p .build
{
  cat atlas/Turnover.lean
  sed '/^import Turnover$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FiveRepair." $2 }' "$src"
} | cloud-lean > .build/FiveRepair.log || { cat .build/FiveRepair.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FiveRepair.log
