#!/bin/sh
set -eu
src=atlas/PhaseODE.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseODE." $2 }' "$src"
} | cloud-lean > .build/PhaseODE.log || { cat .build/PhaseODE.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseODE.log
