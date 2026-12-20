#!/bin/sh
set -eu
src=atlas/PulseProgram.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseProgram." $2 }' "$src"
} | cloud-lean > .build/PulseProgram.log || { cat .build/PulseProgram.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseProgram.log
