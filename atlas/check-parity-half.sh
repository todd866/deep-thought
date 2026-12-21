#!/bin/sh
set -eu
src=atlas/ParityHalf.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean atlas/ThermalTape.lean atlas/ParitySize.lean atlas/ParityBoundary.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityHalf." $2 }' "$src"
} | cloud-lean > .build/ParityHalf.log || { tail -60 .build/ParityHalf.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityHalf.log
