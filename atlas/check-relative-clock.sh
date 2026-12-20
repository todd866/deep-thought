#!/bin/sh
set -eu
src=atlas/RelativeClock.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RelativeClock." $2 }' "$src"
} | cloud-lean > .build/RelativeClock.log || { cat .build/RelativeClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RelativeClock.log
