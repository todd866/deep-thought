#!/bin/sh
set -eu
src=atlas/RelativeReturn.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseTransport.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RelativeReturn." $2 }' "$src"
} | cloud-lean > .build/RelativeReturn.log || { cat .build/RelativeReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RelativeReturn.log
