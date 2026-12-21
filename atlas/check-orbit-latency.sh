#!/bin/sh
set -eu
src=atlas/OrbitLatency.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitLatency." $2 }' "$src"
} | cloud-lean > .build/OrbitLatency.log || { cat .build/OrbitLatency.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitLatency.log
