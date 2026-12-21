#!/bin/sh
set -eu
src=atlas/ReuseEntropy.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReuseEntropy." $2 }' "$src"
} | cloud-lean > .build/ReuseEntropy.log || { tail -60 .build/ReuseEntropy.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReuseEntropy.log
