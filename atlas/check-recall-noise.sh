#!/bin/sh
set -eu
src=atlas/RecallNoise.lean
mkdir -p .build
{
  cat atlas/PulseRecall.lean; sed "/^import /d" atlas/RecallSampling.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecallNoise." $2 }' "$src"
} | cloud-lean > .build/RecallNoise.log || { cat .build/RecallNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecallNoise.log
