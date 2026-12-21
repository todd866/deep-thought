#!/bin/sh
set -eu
src=atlas/TransitionErrors.lean
mkdir -p .build
{
  cat atlas/ReuseEntropy.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TransitionErrors." $2 }' "$src"
} | cloud-lean > .build/TransitionErrors.log || { tail -60 .build/TransitionErrors.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TransitionErrors.log
