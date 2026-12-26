#!/bin/sh
set -eu
src=atlas/LapCue.lean
mkdir -p .build
{
  cat atlas/BlindWriter.lean
  tail -n +2 atlas/JitterWidth.lean
  tail -n +2 atlas/BurstPacking.lean
  tail -n +2 atlas/OrderCost.lean
  tail -n +2 atlas/OverlapClock.lean
  tail -n +2 atlas/RootClock.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LapCue." $2 }' "$src"
} | cloud-lean > .build/LapCue.log || { cat .build/LapCue.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LapCue.log
