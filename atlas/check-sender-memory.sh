#!/bin/sh
set -eu
src=atlas/SenderMemory.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean atlas/DyadicReplay.lean atlas/TolerantReplay.lean atlas/OnlineClock.lean atlas/SparseCorrections.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SenderMemory." $2 }' "$src"
} | cloud-lean > .build/SenderMemory.log || { cat .build/SenderMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SenderMemory.log
