#!/bin/sh
set -eu
src=atlas/RingRelax.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingRelax." $2 }' "$src"
} | cloud-lean > .build/RingRelax.log || { cat .build/RingRelax.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingRelax.log
