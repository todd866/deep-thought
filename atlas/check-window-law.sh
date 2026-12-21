#!/bin/sh
set -eu
src=atlas/WindowLaw.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean atlas/ThermalTape.lean atlas/ParitySize.lean atlas/ParityBoundary.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WindowLaw." $2 }' "$src"
} | cloud-lean > .build/WindowLaw.log || { tail -60 .build/WindowLaw.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WindowLaw.log
