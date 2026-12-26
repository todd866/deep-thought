#!/bin/sh
set -eu
src=atlas/TolerantReplay.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean atlas/DyadicReplay.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TolerantReplay." $2 }' "$src"
} | cloud-lean > .build/TolerantReplay.log || { cat .build/TolerantReplay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TolerantReplay.log
