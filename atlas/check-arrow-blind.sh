#!/bin/sh
set -eu
src=atlas/ArrowBlind.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowBlind." $2 }' "$src"
} | cloud-lean > .build/ArrowBlind.log || { head -45 .build/ArrowBlind.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowBlind.log
