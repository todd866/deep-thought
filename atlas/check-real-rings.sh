#!/bin/sh
set -eu
src=atlas/RealRings.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RealRings." $2 }' "$src"
} | cloud-lean > .build/RealRings.log || { cat .build/RealRings.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RealRings.log
