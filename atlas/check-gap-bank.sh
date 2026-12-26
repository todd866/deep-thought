#!/bin/sh
set -eu
src=atlas/GapBank.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapBank." $2 }' "$src"
} | cloud-lean > .build/GapBank.log || { cat .build/GapBank.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapBank.log
