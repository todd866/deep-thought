#!/bin/sh
set -eu
src=atlas/SilentOrientation.lean
mkdir -p .build
{
  cat atlas/SilentDilation.lean; tail -n +2 atlas/SilentEcho.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentOrientation." $2 }' "$src"
} | cloud-lean > .build/SilentOrientation.log || { cat .build/SilentOrientation.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentOrientation.log
