#!/bin/sh
set -eu
src=atlas/NoisyDirection.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.NoisyDirection." $2 }' "$src"
} | cloud-lean > .build/NoisyDirection.log || { head -45 .build/NoisyDirection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/NoisyDirection.log
