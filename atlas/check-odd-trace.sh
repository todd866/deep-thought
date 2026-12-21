#!/bin/sh
set -eu
src=atlas/OddTrace.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OddTrace." $2 }' "$src"
} | cloud-lean > .build/OddTrace.log || { cat .build/OddTrace.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OddTrace.log
