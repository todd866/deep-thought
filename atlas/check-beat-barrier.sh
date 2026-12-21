#!/bin/sh
set -eu
src=atlas/BeatBarrier.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BeatBarrier." $2 }' "$src"
} | cloud-lean > .build/BeatBarrier.log || { cat .build/BeatBarrier.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BeatBarrier.log
