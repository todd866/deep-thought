#!/bin/sh
set -eu
src=atlas/ReturnPhase.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReturnPhase." $2 }' "$src"
} | cloud-lean > .build/ReturnPhase.log || { cat .build/ReturnPhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReturnPhase.log
