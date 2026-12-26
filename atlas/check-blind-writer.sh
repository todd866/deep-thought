#!/bin/sh
set -eu
src=atlas/BlindWriter.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BlindWriter." $2 }' "$src"
} | cloud-lean > .build/BlindWriter.log || { cat .build/BlindWriter.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BlindWriter.log
