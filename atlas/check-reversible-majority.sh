#!/bin/sh
set -eu
src=atlas/ReversibleMajority.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReversibleMajority." $2 }' "$src"
} | cloud-lean > .build/ReversibleMajority.log || { cat .build/ReversibleMajority.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReversibleMajority.log
