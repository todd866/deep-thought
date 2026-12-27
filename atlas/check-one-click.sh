#!/bin/sh
set -eu
src=atlas/OneClick.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OneClick." $2 }' "$src"
} | cloud-lean > .build/OneClick.log || { cat .build/OneClick.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OneClick.log
