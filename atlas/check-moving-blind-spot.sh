#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MovingBlindSpot.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MovingBlindSpot." $2 }' "$src"
} | cloud-lean > .build/MovingBlindSpot.log || { cat .build/MovingBlindSpot.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MovingBlindSpot.log
