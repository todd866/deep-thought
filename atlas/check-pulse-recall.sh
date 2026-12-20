#!/bin/sh
set -eu
src=atlas/PulseRecall.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseRecall." $2 }' "$src"
} | cloud-lean > .build/PulseRecall.log || { cat .build/PulseRecall.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseRecall.log
