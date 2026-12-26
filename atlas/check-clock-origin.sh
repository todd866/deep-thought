#!/bin/sh
set -eu
src=atlas/ClockOrigin.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean atlas/DyadicReplay.lean atlas/TolerantReplay.lean atlas/OnlineClock.lean atlas/SparseCorrections.lean atlas/SenderMemory.lean atlas/PhasePort.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockOrigin." $2 }' "$src"
} | cloud-lean > .build/ClockOrigin.log || { cat .build/ClockOrigin.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockOrigin.log
