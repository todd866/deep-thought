#!/bin/sh
set -eu
src=atlas/CubeMap.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CubeMap." $2 }' "$src"
} | cloud-lean > .build/CubeMap.log || { cat .build/CubeMap.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CubeMap.log
