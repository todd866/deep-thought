#!/bin/sh
set -eu
src=atlas/ParityBoundary.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean atlas/ThermalTape.lean atlas/ParitySize.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityBoundary." $2 }' "$src"
} | cloud-lean > .build/ParityBoundary.log || { tail -60 .build/ParityBoundary.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityBoundary.log
