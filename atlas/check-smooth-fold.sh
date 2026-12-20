#!/bin/sh
set -eu
src=atlas/SmoothFold.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SmoothFold." $2 }' "$src"
} | cloud-lean > .build/SmoothFold.log || { cat .build/SmoothFold.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SmoothFold.log
