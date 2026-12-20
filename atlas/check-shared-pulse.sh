#!/bin/sh
set -eu
src=atlas/SharedPulse.lean
mkdir -p .build
{
  cat atlas/ReversibleMajority.lean
  sed '/^import ReversibleMajority$/d' atlas/AnytimeMajority.lean
  sed '/^import Mathlib$/d' atlas/Turnover.lean
  sed '/^import Turnover$/d' atlas/Convention.lean
  sed '/^import AnytimeMajority$/d; /^import Convention$/d' atlas/ParityMajority.lean
  sed '/^import ParityMajority$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SharedPulse." $2 }' "$src"
} | cloud-lean > .build/SharedPulse.log || { cat .build/SharedPulse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SharedPulse.log
