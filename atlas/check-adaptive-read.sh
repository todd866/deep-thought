#!/bin/sh
set -eu
src=atlas/AdaptiveRead.lean
mkdir -p .build
{
  cat atlas/PhaseODE.lean
  sed "/^import /d" atlas/GainTrace.lean atlas/PhaseMemory.lean atlas/UnclockedMemory.lean atlas/AgeLabels.lean atlas/GainSensor.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AdaptiveRead." $2 }' "$src"
} | cloud-lean > .build/AdaptiveRead.log || { cat .build/AdaptiveRead.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AdaptiveRead.log
