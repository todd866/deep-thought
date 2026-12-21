#!/bin/sh
set -eu
src=atlas/AngularMemory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AngularMemory." $2 }' "$src"
} | cloud-lean > .build/AngularMemory.log || { cat .build/AngularMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AngularMemory.log
