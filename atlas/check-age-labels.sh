#!/bin/sh
set -eu
src=atlas/AgeLabels.lean
mkdir -p .build
{
  cat atlas/PhaseODE.lean
  sed "/^import /d" atlas/GainTrace.lean atlas/PhaseMemory.lean atlas/UnclockedMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AgeLabels." $2 }' "$src"
} | cloud-lean > .build/AgeLabels.log || { cat .build/AgeLabels.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AgeLabels.log
