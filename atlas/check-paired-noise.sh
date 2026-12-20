#!/bin/sh
set -eu
src=atlas/PairedNoise.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean
  sed "/^import /d" atlas/Overwrite.lean atlas/ScalarMemory.lean atlas/SuffixNoise.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairedNoise." $2 }' "$src"
} | cloud-lean > .build/PairedNoise.log || { cat .build/PairedNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairedNoise.log
