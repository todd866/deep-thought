#!/bin/sh
set -eu
src=atlas/ShearHistory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ShearHistory." $2 }' "$src"
} | cloud-lean > .build/ShearHistory.log || { cat .build/ShearHistory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ShearHistory.log
