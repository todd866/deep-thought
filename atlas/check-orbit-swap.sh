#!/bin/sh
set -eu
src=atlas/OrbitSwap.lean
mkdir -p .build
{
  cat atlas/OrbitLatency.lean; tail -n +2 atlas/OrbitAge.lean; tail -n +2 atlas/OrbitMemory.lean; tail -n +2 atlas/OrbitGraph.lean; tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitSwap." $2 }' "$src"
} | cloud-lean > .build/OrbitSwap.log || { cat .build/OrbitSwap.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitSwap.log
