#!/bin/sh
set -eu
src=atlas/TwoMarkFilms.lean
mkdir -p .build
{
  cat atlas/TwoMarkArrow.lean
  sed '/^import atlas.TwoMarkArrow$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TwoMarkFilms." $2 }' "$src"
} | cloud-lean > .build/TwoMarkFilms.log || { head -45 .build/TwoMarkFilms.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TwoMarkFilms.log
