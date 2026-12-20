#!/bin/sh
set -eu
src=atlas/GainSensor.lean
mkdir -p .build
{
  cat atlas/PhaseODE.lean
  sed "/^import /d" atlas/GainTrace.lean atlas/PhaseMemory.lean atlas/UnclockedMemory.lean atlas/AgeLabels.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GainSensor." $2 }' "$src"
} | cloud-lean > .build/GainSensor.log || { cat .build/GainSensor.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GainSensor.log
