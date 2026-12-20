#!/bin/sh
set -eu
src=atlas/ContinuousRing.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ContinuousRing." $2 }' "$src"
} | cloud-lean > .build/ContinuousRing.log || { cat .build/ContinuousRing.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ContinuousRing.log
