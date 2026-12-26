#!/bin/sh
set -eu
src=atlas/SparseCorrections.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean atlas/DyadicReplay.lean atlas/TolerantReplay.lean atlas/OnlineClock.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SparseCorrections." $2 }' "$src"
} | cloud-lean > .build/SparseCorrections.log || { cat .build/SparseCorrections.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SparseCorrections.log
