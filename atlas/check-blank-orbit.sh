#!/bin/sh
set -eu
src=atlas/BlankOrbit.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BlankOrbit." $2 }' "$src"
} | cloud-lean > .build/BlankOrbit.log || { cat .build/BlankOrbit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BlankOrbit.log
