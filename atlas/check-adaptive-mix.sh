#!/bin/sh
set -eu
src=atlas/AdaptiveMix.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AdaptiveMix." $2 }' "$src"
} | cloud-lean > .build/AdaptiveMix.log || { cat .build/AdaptiveMix.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AdaptiveMix.log
