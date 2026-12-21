#!/bin/sh
set -eu
src=atlas/SilentEcho.lean
mkdir -p .build
{
  cat atlas/SilentDilation.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentEcho." $2 }' "$src"
} | cloud-lean > .build/SilentEcho.log || { cat .build/SilentEcho.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentEcho.log
