#!/bin/sh
set -eu
src=atlas/ScalarReturn.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ScalarReturn." $2 }' "$src"
} | cloud-lean > .build/ScalarReturn.log || { cat .build/ScalarReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ScalarReturn.log
