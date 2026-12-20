#!/bin/sh
set -eu
src=atlas/SuffixNoise.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean
  sed "/^import /d" atlas/Overwrite.lean atlas/ScalarMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SuffixNoise." $2 }' "$src"
} | cloud-lean > .build/SuffixNoise.log || { cat .build/SuffixNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SuffixNoise.log
