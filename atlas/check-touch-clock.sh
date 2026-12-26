#!/bin/sh
set -eu
src=atlas/TouchClock.lean
mkdir -p .build
{
  cat atlas/BlindWriter.lean
  tail -n +2 atlas/JitterWidth.lean
  tail -n +2 atlas/BurstPacking.lean
  tail -n +2 atlas/OrderCost.lean
  tail -n +2 atlas/OverlapClock.lean
  tail -n +2 atlas/RootClock.lean
  tail -n +2 atlas/LapCue.lean
  tail -n +2 atlas/NoCue.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TouchClock." $2 }' "$src"
} | cloud-lean > .build/TouchClock.log || { cat .build/TouchClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TouchClock.log
