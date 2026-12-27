#!/bin/sh
set -eu
src=atlas/OrbitClick.lean
mkdir -p .build
{
  cat atlas/OrbitMachine.lean
  sed '/^import /d' atlas/OneClick.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitClick." $2 }' "$src"
} | cloud-lean > .build/OrbitClick.log || { cat .build/OrbitClick.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitClick.log
