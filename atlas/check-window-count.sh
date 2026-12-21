#!/bin/sh
set -eu
src=atlas/WindowCount.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean atlas/ThermalTape.lean atlas/ParitySize.lean atlas/ParityBoundary.lean atlas/ParityEnds.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WindowCount." $2 }' "$src"
} | cloud-lean > .build/WindowCount.log || { tail -60 .build/WindowCount.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WindowCount.log
