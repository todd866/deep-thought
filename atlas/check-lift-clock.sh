#!/bin/sh
set -eu
src=atlas/LiftClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LiftClock." $2 }' "$src"
} | cloud-lean > .build/LiftClock.log || { cat .build/LiftClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LiftClock.log
