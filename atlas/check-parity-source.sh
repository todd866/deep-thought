#!/bin/sh
set -eu
src=atlas/ParitySource.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParitySource." $2 }' "$src"
} | cloud-lean > .build/ParitySource.log || { head -45 .build/ParitySource.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParitySource.log
