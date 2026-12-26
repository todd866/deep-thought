#!/bin/sh
set -eu
src=atlas/NoisyRun.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.NoisyRun." $2 }' "$src"
} | cloud-lean > .build/NoisyRun.log || { head -45 .build/NoisyRun.log; exit 1; }
python3 -B models/axioms.py "$src" .build/NoisyRun.log
