#!/bin/sh
set -eu
src=atlas/RecallSampling.lean
mkdir -p .build
{
  cat atlas/PulseRecall.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecallSampling." $2 }' "$src"
} | cloud-lean > .build/RecallSampling.log || { cat .build/RecallSampling.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecallSampling.log
