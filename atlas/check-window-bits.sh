#!/bin/sh
set -eu
src=atlas/WindowBits.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean atlas/ThermalTape.lean atlas/ParitySize.lean atlas/ParityBoundary.lean atlas/ParityEnds.lean atlas/WindowCount.lean atlas/ParityHalf.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WindowBits." $2 }' "$src"
} | cloud-lean > .build/WindowBits.log || { tail -60 .build/WindowBits.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WindowBits.log
