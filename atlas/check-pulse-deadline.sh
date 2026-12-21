#!/bin/sh
set -eu
src=atlas/PulseDeadline.lean
mkdir -p .build
{
  cat atlas/PulseProgram.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseDeadline." $2 }' "$src"
} | cloud-lean > .build/PulseDeadline.log || { cat .build/PulseDeadline.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseDeadline.log
