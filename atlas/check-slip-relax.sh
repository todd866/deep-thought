#!/bin/sh
set -eu
src=atlas/SlipRelax.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipRelax." $2 }' "$src"
} | cloud-lean > .build/SlipRelax.log || { cat .build/SlipRelax.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipRelax.log
