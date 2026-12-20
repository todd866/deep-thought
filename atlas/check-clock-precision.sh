#!/bin/sh
set -eu
src=atlas/ClockPrecision.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockPrecision." $2 }' "$src"
} | cloud-lean > .build/ClockPrecision.log || { cat .build/ClockPrecision.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockPrecision.log
