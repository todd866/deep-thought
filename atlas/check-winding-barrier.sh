#!/bin/sh
set -eu
src=atlas/WindingBarrier.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WindingBarrier." $2 }' "$src"
} | cloud-lean > .build/WindingBarrier.log || { cat .build/WindingBarrier.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WindingBarrier.log
