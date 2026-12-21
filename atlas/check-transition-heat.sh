#!/bin/sh
set -eu
src=atlas/TransitionHeat.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" atlas/TransitionErrors.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TransitionHeat." $2 }' "$src"
} | cloud-lean > .build/TransitionHeat.log || { tail -60 .build/TransitionHeat.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TransitionHeat.log
