#!/bin/sh
set -eu
src=atlas/AnonymousClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AnonymousClock." $2 }' "$src"
} | cloud-lean > .build/AnonymousClock.log || { cat .build/AnonymousClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AnonymousClock.log
