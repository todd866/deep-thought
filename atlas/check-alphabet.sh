#!/bin/sh
set -eu
src=atlas/Alphabet.lean
mkdir -p .build
{
  cat atlas/PathPop.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Alphabet." $2 }' "$src"
} | cloud-lean > .build/Alphabet.log || { cat .build/Alphabet.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Alphabet.log
