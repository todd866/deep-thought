#!/bin/sh
set -eu
src=atlas/PulseRead.lean
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed "/^import /d" atlas/FiniteObserver.lean atlas/MemoryClock.lean atlas/BlockMemory.lean atlas/PhaseSupply.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseRead." $2 }' "$src"
} | cloud-lean > .build/PulseRead.log || { cat .build/PulseRead.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseRead.log
