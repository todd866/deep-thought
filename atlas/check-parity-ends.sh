#!/bin/sh
set -eu
src=atlas/ParityEnds.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean atlas/ThermalTape.lean atlas/ParitySize.lean atlas/ParityBoundary.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityEnds." $2 }' "$src"
} | cloud-lean > .build/ParityEnds.log || { tail -60 .build/ParityEnds.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityEnds.log
