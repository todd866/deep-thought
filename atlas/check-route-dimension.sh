#!/bin/sh
set -eu
src=atlas/RouteDimension.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RouteDimension." $2 }' "$src"
} | cloud-lean > .build/RouteDimension.log || { cat .build/RouteDimension.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RouteDimension.log
