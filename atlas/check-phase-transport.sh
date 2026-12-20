#!/bin/sh
set -eu
src=atlas/PhaseTransport.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseTransport." $2 }' "$src"
} | cloud-lean > .build/PhaseTransport.log || { cat .build/PhaseTransport.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseTransport.log
