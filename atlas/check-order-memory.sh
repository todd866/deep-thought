#!/bin/sh
set -eu
src=atlas/OrderMemory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrderMemory." $2 }' "$src"
} | cloud-lean > .build/OrderMemory.log || { cat .build/OrderMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrderMemory.log
