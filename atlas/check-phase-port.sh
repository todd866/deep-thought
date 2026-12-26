#!/bin/sh
set -eu
src=atlas/PhasePort.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean atlas/DyadicReplay.lean atlas/TolerantReplay.lean atlas/OnlineClock.lean atlas/SparseCorrections.lean atlas/SenderMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhasePort." $2 }' "$src"
} | cloud-lean > .build/PhasePort.log || { cat .build/PhasePort.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhasePort.log
