#!/bin/sh
set -eu
src=atlas/TwoCosine.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean atlas/RealRings.lean atlas/FiniteBits.lean atlas/ClockOrbit.lean atlas/ClockBudget.lean atlas/ClockWords.lean atlas/ClockPaths.lean atlas/PhaseSlips.lean atlas/SlipSpeed.lean atlas/HiddenTravel.lean atlas/PhaseAction.lean atlas/StaggeredAction.lean atlas/TimingCircle.lean atlas/PhaseRank.lean atlas/PhaseFeedback.lean atlas/PhaseKernel.lean atlas/CosineBarrier.lean atlas/PhaseObstruction.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TwoCosine." $2 }' "$src"
} | cloud-lean > .build/TwoCosine.log || { cat .build/TwoCosine.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TwoCosine.log
