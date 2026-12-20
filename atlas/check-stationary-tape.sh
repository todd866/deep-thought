#!/bin/sh
set -eu
src=atlas/StationaryTape.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.StationaryTape." $2 }' "$src"
} | cloud-lean > .build/StationaryTape.log || { cat .build/StationaryTape.log; exit 1; }
python3 -B models/axioms.py "$src" .build/StationaryTape.log
