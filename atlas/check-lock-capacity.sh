#!/bin/sh
set -eu
src=atlas/LockCapacity.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LockCapacity." $2 }' "$src"
} | cloud-lean > .build/LockCapacity.log || { head -45 .build/LockCapacity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LockCapacity.log
