#!/bin/sh
set -eu
src=atlas/MemoryClock.lean
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed "/^import /d" atlas/FiniteObserver.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MemoryClock." $2 }' "$src"
} | cloud-lean > .build/MemoryClock.log || { cat .build/MemoryClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MemoryClock.log
