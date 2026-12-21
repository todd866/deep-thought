#!/bin/sh
set -eu
src=atlas/HiddenDynamics.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenDynamics." $2 }' "$src"
} | cloud-lean > .build/HiddenDynamics.log || { cat .build/HiddenDynamics.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenDynamics.log
