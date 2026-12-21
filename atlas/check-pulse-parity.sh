#!/bin/sh
set -eu
src=atlas/PulseParity.lean
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed "/^import /d" atlas/FiniteObserver.lean atlas/MemoryClock.lean atlas/BlockMemory.lean atlas/PhaseSupply.lean atlas/PulseRead.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseParity." $2 }' "$src"
} | cloud-lean > .build/PulseParity.log || { cat .build/PulseParity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseParity.log
