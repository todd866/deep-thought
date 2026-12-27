#!/bin/sh
set -eu
src=atlas/AreaPlanes.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AreaPlanes." $2 }' "$src"
} | cloud-lean > .build/AreaPlanes.log || { cat .build/AreaPlanes.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AreaPlanes.log
