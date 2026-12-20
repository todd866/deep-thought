#!/bin/sh
set -eu
src=atlas/BlockMemory.lean
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed "/^import /d" atlas/FiniteObserver.lean atlas/MemoryClock.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BlockMemory." $2 }' "$src"
} | cloud-lean > .build/BlockMemory.log || { cat .build/BlockMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BlockMemory.log
