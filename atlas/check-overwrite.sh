#!/bin/sh
set -eu
src=atlas/Overwrite.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean
  sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Overwrite." $2 }' "$src"
} | cloud-lean > .build/Overwrite.log || { cat .build/Overwrite.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Overwrite.log
