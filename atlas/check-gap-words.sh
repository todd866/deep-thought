#!/bin/sh
set -eu
src=atlas/GapWords.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapWords." $2 }' "$src"
} | cloud-lean > .build/GapWords.log || { cat .build/GapWords.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapWords.log
