#!/bin/sh
set -eu
src=atlas/QuestionMenu.lean
mkdir -p .build
{
  cat atlas/PhaseODE.lean
  sed "/^import /d" atlas/GainTrace.lean atlas/PhaseMemory.lean atlas/UnclockedMemory.lean atlas/AgeLabels.lean atlas/GainSensor.lean atlas/AdaptiveRead.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.QuestionMenu." $2 }' "$src"
} | cloud-lean > .build/QuestionMenu.log || { cat .build/QuestionMenu.log; exit 1; }
python3 -B models/axioms.py "$src" .build/QuestionMenu.log
