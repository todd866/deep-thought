#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/AlignedTail.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AlignedTail." $2 }' "$src"
} | cloud-lean > .build/AlignedTail.log || { cat .build/AlignedTail.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AlignedTail.log
