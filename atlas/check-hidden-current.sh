#!/bin/sh
set -eu
src=atlas/HiddenCurrent.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenCurrent." $2 }' "$src"
} | cloud-lean > .build/HiddenCurrent.log || { cat .build/HiddenCurrent.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenCurrent.log
