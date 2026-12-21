#!/bin/sh
set -eu
src=atlas/OrbitAge.lean
mkdir -p .build
{
  cat atlas/OrbitLatency.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitAge." $2 }' "$src"
} | cloud-lean > .build/OrbitAge.log || { cat .build/OrbitAge.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitAge.log
