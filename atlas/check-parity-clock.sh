#!/bin/sh
set -eu
src=atlas/ParityClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityClock." $2 }' "$src"
} | cloud-lean > .build/ParityClock.log || { head -45 .build/ParityClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityClock.log
