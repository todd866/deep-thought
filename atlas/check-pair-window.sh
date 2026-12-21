#!/bin/sh
set -eu
src=atlas/PairWindow.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean atlas/ThermalTape.lean atlas/ParitySize.lean atlas/ParityBoundary.lean atlas/ParityEnds.lean atlas/WindowReader.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairWindow." $2 }' "$src"
} | cloud-lean > .build/PairWindow.log || { tail -60 .build/PairWindow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairWindow.log
