#!/bin/sh
set -eu
src=atlas/EnergyTail.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EnergyTail." $2 }' "$src"
} | cloud-lean > .build/EnergyTail.log || { cat .build/EnergyTail.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EnergyTail.log
