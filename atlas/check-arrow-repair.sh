#!/bin/sh
set -eu
src=atlas/ArrowRepair.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowRepair." $2 }' "$src"
} | cloud-lean > .build/ArrowRepair.log || { head -45 .build/ArrowRepair.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowRepair.log
