#!/bin/sh
set -eu
src=atlas/PhaseCarry.lean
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
  tail -n +2 atlas/LapRigidity.lean
  tail -n +2 atlas/LapProgram.lean
  tail -n +2 atlas/SweepClock.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseCarry." $2 }' "$src"
} | cloud-lean > .build/PhaseCarry.log || { cat .build/PhaseCarry.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseCarry.log
