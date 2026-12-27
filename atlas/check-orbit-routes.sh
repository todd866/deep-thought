#!/bin/sh
set -eu
src=atlas/OrbitRoutes.lean
mkdir -p .build
{
  cat atlas/AreaPlanes.lean
  sed '/^import /d' atlas/AreaReset.lean
  sed '/^import /d' atlas/AreaProgram.lean
  sed '/^import /d' atlas/OrbitMachine.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrbitRoutes." $2 }' "$src"
} | cloud-lean > .build/OrbitRoutes.log || { cat .build/OrbitRoutes.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrbitRoutes.log
