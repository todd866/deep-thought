#!/bin/sh
set -eu
src=atlas/ClipSurgery.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClipSurgery." $2 }' "$src"
} | cloud-lean > .build/ClipSurgery.log || { cat .build/ClipSurgery.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClipSurgery.log
