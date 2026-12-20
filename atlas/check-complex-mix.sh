#!/bin/sh
set -eu
src=atlas/ComplexMix.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ComplexMix." $2 }' "$src"
} | cloud-lean > .build/ComplexMix.log || { cat .build/ComplexMix.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ComplexMix.log
