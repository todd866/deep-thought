#!/bin/sh
set -eu
src=atlas/PeriodLimit.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeriodLimit." $2 }' "$src"
} | cloud-lean > .build/PeriodLimit.log || { cat .build/PeriodLimit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeriodLimit.log
