#!/bin/sh
set -eu
src=atlas/RunClasses.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RunClasses." $2 }' "$src"
} | cloud-lean > .build/RunClasses.log || { head -45 .build/RunClasses.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RunClasses.log
