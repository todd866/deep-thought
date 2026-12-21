#!/bin/sh
set -eu
src=atlas/FivePhase.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FivePhase." $2 }' "$src"
} | cloud-lean > .build/FivePhase.log || { cat .build/FivePhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FivePhase.log
