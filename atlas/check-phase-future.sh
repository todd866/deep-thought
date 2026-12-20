#!/bin/sh
set -eu
src=atlas/PhaseFuture.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean atlas/RealRings.lean atlas/FiniteBits.lean atlas/ClockOrbit.lean atlas/ClockBudget.lean atlas/ClockWords.lean atlas/ClockPaths.lean atlas/PhaseSlips.lean atlas/SlipSpeed.lean atlas/HiddenTravel.lean atlas/PhaseAction.lean atlas/StaggeredAction.lean atlas/TimingCircle.lean atlas/PhaseRank.lean atlas/PhaseFeedback.lean atlas/PhasePacking.lean atlas/PhaseThree.lean atlas/PhaseSequence.lean atlas/PhaseOrder.lean atlas/PhaseHidden.lean atlas/PhaseDrift.lean atlas/PhaseSpacing.lean atlas/PhaseNerve.lean atlas/PhaseCube.lean atlas/PhaseCorners.lean atlas/PhaseLimit.lean atlas/PhaseDensity.lean atlas/PhaseChain.lean atlas/PhaseSphere.lean atlas/PhaseGraph.lean atlas/PhaseLocal.lean atlas/PhaseLocalHole.lean atlas/PhasePath.lean atlas/PhasePulse.lean atlas/PhaseBreath.lean atlas/PhaseWordFlow.lean atlas/PhaseOrbitLaw.lean atlas/PhaseDriver.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseFuture." $2 }' "$src"
} | cloud-lean > .build/PhaseFuture.log || { cat .build/PhaseFuture.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseFuture.log
