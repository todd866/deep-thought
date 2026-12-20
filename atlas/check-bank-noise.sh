#!/bin/sh
set -eu
src=atlas/BankNoise.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean
  sed "/^import /d" atlas/Overwrite.lean atlas/ScalarMemory.lean atlas/SuffixNoise.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BankNoise." $2 }' "$src"
} | cloud-lean > .build/BankNoise.log || { cat .build/BankNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BankNoise.log
