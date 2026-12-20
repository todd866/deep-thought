#!/bin/sh
set -eu
src=atlas/PhaseSharp.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean atlas/RealRings.lean atlas/FiniteBits.lean atlas/ClockOrbit.lean atlas/ClockBudget.lean atlas/ClockWords.lean atlas/ClockPaths.lean atlas/PhaseSlips.lean atlas/SlipSpeed.lean atlas/HiddenTravel.lean atlas/PhaseAction.lean atlas/StaggeredAction.lean atlas/TimingCircle.lean atlas/PhaseRank.lean atlas/PhaseFeedback.lean atlas/PhasePacking.lean atlas/PhaseThree.lean atlas/PhaseSequence.lean atlas/PhaseOrder.lean atlas/PhaseHidden.lean atlas/PhaseDrift.lean atlas/PhaseSpacing.lean atlas/PhaseNerve.lean atlas/PhaseAmplify.lean atlas/PhaseSpectrum.lean atlas/PhaseBit.lean atlas/PhaseTolerance.lean atlas/PhaseBoundary.lean atlas/PhaseSplit.lean atlas/PhaseRamp.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseSharp." $2 }' "$src"
} | cloud-lean > .build/PhaseSharp.log || { cat .build/PhaseSharp.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseSharp.log
