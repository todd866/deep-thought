#!/bin/sh
set -eu
src=atlas/PhaseSlips.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean atlas/RealRings.lean atlas/FiniteBits.lean atlas/ClockOrbit.lean atlas/ClockBudget.lean atlas/ClockWords.lean atlas/ClockPaths.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseSlips." $2 }' "$src"
} | cloud-lean > .build/PhaseSlips.log || { cat .build/PhaseSlips.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseSlips.log
