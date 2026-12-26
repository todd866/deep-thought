#!/bin/sh
set -eu
src=atlas/PulseGaps.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseGaps." $2 }' "$src"
} | cloud-lean > .build/PulseGaps.log || { cat .build/PulseGaps.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseGaps.log
