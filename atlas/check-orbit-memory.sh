#!/bin/sh
set -eu
src=atlas/OrbitMemory.lean
mkdir -p .build
{
  cat atlas/OrbitLatency.lean; tail -n +2 atlas/OrbitAge.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitMemory." $2 }' "$src"
} | cloud-lean > .build/OrbitMemory.log || { cat .build/OrbitMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitMemory.log
