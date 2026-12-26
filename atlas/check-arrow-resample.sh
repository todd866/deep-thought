#!/bin/sh
set -eu
src=atlas/ArrowResample.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowResample." $2 }' "$src"
} | cloud-lean > .build/ArrowResample.log || { head -45 .build/ArrowResample.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowResample.log
