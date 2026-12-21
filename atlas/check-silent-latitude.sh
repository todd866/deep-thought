#!/bin/sh
set -eu
src=atlas/SilentLatitude.lean
mkdir -p .build
{
  cat atlas/SilentDilation.lean; tail -n +2 atlas/SilentEcho.lean; tail -n +2 atlas/SilentOrientation.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentLatitude." $2 }' "$src"
} | cloud-lean > .build/SilentLatitude.log || { cat .build/SilentLatitude.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentLatitude.log
