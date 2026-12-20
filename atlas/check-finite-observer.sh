#!/bin/sh
set -eu
src=atlas/FiniteObserver.lean
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed "/^import PeriodLimit/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FiniteObserver." $2 }' "$src"
} | cloud-lean > .build/FiniteObserver.log || { cat .build/FiniteObserver.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FiniteObserver.log
