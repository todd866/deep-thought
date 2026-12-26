#!/bin/sh
set -eu
src=atlas/LapRigidity.lean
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
  tail -n +2 atlas/TouchClock.lean
  tail -n +2 atlas/LapLoop.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LapRigidity." $2 }' "$src"
} | cloud-lean > .build/LapRigidity.log || { cat .build/LapRigidity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LapRigidity.log
