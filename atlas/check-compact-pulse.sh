#!/bin/sh
set -eu
src=atlas/CompactPulse.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean; tail -n +2 atlas/PulseMemory.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CompactPulse." $2 }' "$src"
} | cloud-lean > .build/CompactPulse.log || { cat .build/CompactPulse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CompactPulse.log
