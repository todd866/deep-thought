#!/bin/sh
set -eu
src=atlas/JitterWidth.lean
mkdir -p .build
{
  cat atlas/BlindWriter.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.JitterWidth." $2 }' "$src"
} | cloud-lean > .build/JitterWidth.log || { cat .build/JitterWidth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/JitterWidth.log
