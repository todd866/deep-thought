#!/bin/sh
set -eu
src=atlas/BeatCapture.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BeatCapture." $2 }' "$src"
} | cloud-lean > .build/BeatCapture.log || { cat .build/BeatCapture.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BeatCapture.log
