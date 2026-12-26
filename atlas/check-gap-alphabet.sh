#!/bin/sh
set -eu
src=atlas/GapAlphabet.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapAlphabet." $2 }' "$src"
} | cloud-lean > .build/GapAlphabet.log || { head -45 .build/GapAlphabet.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapAlphabet.log
