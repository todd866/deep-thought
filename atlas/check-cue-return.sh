#!/bin/sh
set -eu
src=atlas/CueReturn.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CueReturn." $2 }' "$src"
} | cloud-lean > .build/CueReturn.log || { cat .build/CueReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CueReturn.log
