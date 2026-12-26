#!/bin/sh
set -eu
src=atlas/StopGeometry.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.StopGeometry." $2 }' "$src"
} | cloud-lean > .build/StopGeometry.log || { cat .build/StopGeometry.log; exit 1; }
python3 -B models/axioms.py "$src" .build/StopGeometry.log
