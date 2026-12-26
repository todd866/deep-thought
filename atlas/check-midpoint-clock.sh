#!/bin/sh
set -eu
src=atlas/MidpointClock.lean
mkdir -p .build
{
  cat atlas/DriftingRecord.lean
  tail -n +2 atlas/TritRelay.lean
  tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MidpointClock." $2 }' "$src"
} | cloud-lean > .build/MidpointClock.log || { cat .build/MidpointClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MidpointClock.log
