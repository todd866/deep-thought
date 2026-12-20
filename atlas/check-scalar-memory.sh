#!/bin/sh
set -eu
src=atlas/ScalarMemory.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean
  sed "/^import /d" atlas/Overwrite.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ScalarMemory." $2 }' "$src"
} | cloud-lean > .build/ScalarMemory.log || { cat .build/ScalarMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ScalarMemory.log
