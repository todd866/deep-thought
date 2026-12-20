#!/bin/sh
# Check both sources in dependency order on a fresh Mathlib worker.
set -eu
src=atlas/ReturnClock.lean
mkdir -p .build
{
  cat atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReturnClock." $2 }' "$src"
} | cloud-lean > .build/ReturnClock.log || { cat .build/ReturnClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReturnClock.log
