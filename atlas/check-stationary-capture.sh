#!/bin/sh
set -eu
src=atlas/StationaryCapture.lean
mkdir -p .build
{
  cat atlas/BeatCapture.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.StationaryCapture." $2 }' "$src"
} | cloud-lean > .build/StationaryCapture.log || { cat .build/StationaryCapture.log; exit 1; }
python3 -B models/axioms.py "$src" .build/StationaryCapture.log
