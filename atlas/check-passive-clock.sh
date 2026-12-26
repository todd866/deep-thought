#!/bin/sh
set -eu
src=atlas/PassiveClock.lean
mkdir -p .build
{
  cat atlas/PeakMemory.lean
  tail -n +2 atlas/PeakCapacity.lean
  tail -n +2 atlas/PeakStarts.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PassiveClock." $2 }' "$src"
} | cloud-lean > .build/PassiveClock.log || { cat .build/PassiveClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PassiveClock.log
