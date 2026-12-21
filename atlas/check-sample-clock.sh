#!/bin/sh
set -eu
src=atlas/SampleClock.lean
mkdir -p .build
{
  cat atlas/LiftClock.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SampleClock." $2 }' "$src"
} | cloud-lean > .build/SampleClock.log || { cat .build/SampleClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SampleClock.log
