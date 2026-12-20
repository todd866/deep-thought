#!/bin/sh
set -eu
src=atlas/ReversibleBlock.lean
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed "/^import /d" atlas/FiniteObserver.lean atlas/MemoryClock.lean atlas/BlockMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReversibleBlock." $2 }' "$src"
} | cloud-lean > .build/ReversibleBlock.log || { cat .build/ReversibleBlock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReversibleBlock.log
