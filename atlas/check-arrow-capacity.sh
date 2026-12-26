#!/bin/sh
set -eu
src=atlas/ArrowCapacity.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowCapacity." $2 }' "$src"
} | cloud-lean > .build/ArrowCapacity.log || { head -45 .build/ArrowCapacity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowCapacity.log
