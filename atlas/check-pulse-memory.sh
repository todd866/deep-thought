#!/bin/sh
set -eu
src=atlas/PulseMemory.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseMemory." $2 }' "$src"
} | cloud-lean > .build/PulseMemory.log || { cat .build/PulseMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseMemory.log
