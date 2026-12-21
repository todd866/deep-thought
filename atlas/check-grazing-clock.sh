#!/bin/sh
set -eu
src=atlas/GrazingClock.lean
mkdir -p .build
{
  cat atlas/GapBoundary.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GrazingClock." $2 }' "$src"
} | cloud-lean > .build/GrazingClock.log || { cat .build/GrazingClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GrazingClock.log
