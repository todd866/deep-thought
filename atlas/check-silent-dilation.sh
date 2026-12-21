#!/bin/sh
set -eu
src=atlas/SilentDilation.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentDilation." $2 }' "$src"
} | cloud-lean > .build/SilentDilation.log || { cat .build/SilentDilation.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentDilation.log
