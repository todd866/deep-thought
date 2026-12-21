#!/bin/sh
set -eu
src=atlas/PhaseSupply.lean
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed "/^import /d" atlas/FiniteObserver.lean atlas/MemoryClock.lean atlas/BlockMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseSupply." $2 }' "$src"
} | cloud-lean > .build/PhaseSupply.log || { cat .build/PhaseSupply.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseSupply.log
