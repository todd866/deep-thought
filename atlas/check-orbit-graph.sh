#!/bin/sh
set -eu
src=atlas/OrbitGraph.lean
mkdir -p .build
{
  cat atlas/OrbitLatency.lean; tail -n +2 atlas/OrbitAge.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitGraph." $2 }' "$src"
} | cloud-lean > .build/OrbitGraph.log || { cat .build/OrbitGraph.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitGraph.log
