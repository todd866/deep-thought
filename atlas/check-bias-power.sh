#!/bin/sh
set -eu
src=atlas/BiasPower.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BiasPower." $2 }' "$src"
} | cloud-lean > .build/BiasPower.log || { cat .build/BiasPower.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BiasPower.log
