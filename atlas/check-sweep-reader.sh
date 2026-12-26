#!/bin/sh
set -eu
src=atlas/SweepReader.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SweepReader." $2 }' "$src"
} | cloud-lean > .build/SweepReader.log || { head -45 .build/SweepReader.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SweepReader.log
