#!/bin/sh
set -eu
src=atlas/ReversibleScan.lean
mkdir -p .build
{
  cat atlas/ReversibleMajority.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReversibleScan." $2 }' "$src"
} | cloud-lean > .build/ReversibleScan.log || { cat .build/ReversibleScan.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReversibleScan.log
