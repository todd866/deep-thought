#!/bin/sh
set -eu
src=atlas/OrbitMachine.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitMachine." $2 }' "$src"
} | cloud-lean > .build/OrbitMachine.log || { cat .build/OrbitMachine.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitMachine.log
