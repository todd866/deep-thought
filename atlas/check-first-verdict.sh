#!/bin/sh
set -eu
src=atlas/FirstVerdict.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FirstVerdict." $2 }' "$src"
} | cloud-lean > .build/FirstVerdict.log || { cat .build/FirstVerdict.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FirstVerdict.log
