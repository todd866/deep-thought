#!/bin/sh
set -eu
src=atlas/WeakSpare.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean atlas/RealRings.lean atlas/Erasure.lean atlas/OneSpare.lean atlas/PhaseErasure.lean atlas/RepairBudget.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WeakSpare." $2 }' "$src"
} | cloud-lean > .build/WeakSpare.log || { cat .build/WeakSpare.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WeakSpare.log
