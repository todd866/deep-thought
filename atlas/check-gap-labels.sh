#!/bin/sh
set -eu
src=atlas/GapLabels.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapLabels." $2 }' "$src"
} | cloud-lean > .build/GapLabels.log || { cat .build/GapLabels.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapLabels.log
