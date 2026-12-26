#!/bin/sh
set -eu
src=atlas/DyadicReplay.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DyadicReplay." $2 }' "$src"
} | cloud-lean > .build/DyadicReplay.log || { cat .build/DyadicReplay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DyadicReplay.log
