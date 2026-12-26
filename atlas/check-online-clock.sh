#!/bin/sh
set -eu
src=atlas/OnlineClock.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean atlas/DyadicReplay.lean atlas/TolerantReplay.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OnlineClock." $2 }' "$src"
} | cloud-lean > .build/OnlineClock.log || { cat .build/OnlineClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OnlineClock.log
