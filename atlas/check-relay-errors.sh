#!/bin/sh
set -eu
src=atlas/RelayErrors.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RelayErrors." $2 }' "$src"
} | cloud-lean > .build/RelayErrors.log || { cat .build/RelayErrors.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RelayErrors.log
