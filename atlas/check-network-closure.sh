#!/bin/sh
set -eu
src=atlas/NetworkClosure.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.NetworkClosure." $2 }' "$src"
} | cloud-lean > .build/NetworkClosure.log || { cat .build/NetworkClosure.log; exit 1; }
python3 -B models/axioms.py "$src" .build/NetworkClosure.log
