#!/bin/sh
set -eu
src=atlas/ParityMajority.lean
mkdir -p .build
{
  cat atlas/ReversibleMajority.lean
  sed '/^import ReversibleMajority$/d' atlas/AnytimeMajority.lean
  sed '/^import Mathlib$/d' atlas/Turnover.lean
  sed '/^import Turnover$/d' atlas/Convention.lean
  sed '/^import AnytimeMajority$/d; /^import Convention$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityMajority." $2 }' "$src"
} | cloud-lean > .build/ParityMajority.log || { cat .build/ParityMajority.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityMajority.log
