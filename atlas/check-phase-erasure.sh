#!/bin/sh
set -eu
src=atlas/PhaseErasure.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean atlas/RealRings.lean atlas/Erasure.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseErasure." $2 }' "$src"
} | cloud-lean > .build/PhaseErasure.log || { cat .build/PhaseErasure.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseErasure.log
