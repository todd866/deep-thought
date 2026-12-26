#!/bin/sh
set -eu
src=atlas/BlankDensity.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BlankDensity." $2 }' "$src"
} | cloud-lean > .build/BlankDensity.log || { head -45 .build/BlankDensity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BlankDensity.log
