#!/bin/sh
set -eu
src=atlas/ThermalTape.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ThermalTape." $2 }' "$src"
} | cloud-lean > .build/ThermalTape.log || { tail -60 .build/ThermalTape.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ThermalTape.log
