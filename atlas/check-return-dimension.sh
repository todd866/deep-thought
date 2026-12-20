#!/bin/sh
set -eu
src=atlas/ReturnDimension.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReturnDimension." $2 }' "$src"
} | cloud-lean > .build/ReturnDimension.log || { cat .build/ReturnDimension.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReturnDimension.log
