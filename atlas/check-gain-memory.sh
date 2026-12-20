#!/bin/sh
set -eu
src=atlas/GainMemory.lean
mkdir -p .build
{
  cat atlas/GainTrace.lean
  sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GainMemory." $2 }' "$src"
} | cloud-lean > .build/GainMemory.log || { cat .build/GainMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GainMemory.log
