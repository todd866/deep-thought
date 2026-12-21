#!/bin/sh
set -eu
src=atlas/GapBoundary.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapBoundary." $2 }' "$src"
} | cloud-lean > .build/GapBoundary.log || { cat .build/GapBoundary.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapBoundary.log
