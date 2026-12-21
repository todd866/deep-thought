#!/bin/sh
set -eu
src=atlas/PeakClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeakClock." $2 }' "$src"
} | cloud-lean > .build/PeakClock.log || { cat .build/PeakClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeakClock.log
