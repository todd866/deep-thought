#!/bin/sh
set -eu
src=atlas/CollectiveRead.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CollectiveRead." $2 }' "$src"
} | cloud-lean > .build/CollectiveRead.log || { cat .build/CollectiveRead.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CollectiveRead.log
