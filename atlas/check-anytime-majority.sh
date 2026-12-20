#!/bin/sh
set -eu
src=atlas/AnytimeMajority.lean
mkdir -p .build
{
  cat atlas/ReversibleMajority.lean
  sed '/^import ReversibleMajority$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AnytimeMajority." $2 }' "$src"
} | cloud-lean > .build/AnytimeMajority.log || { cat .build/AnytimeMajority.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AnytimeMajority.log
