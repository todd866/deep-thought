#!/bin/sh
set -eu
src=atlas/HiddenBeat.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenBeat." $2 }' "$src"
} | cloud-lean > .build/HiddenBeat.log || { cat .build/HiddenBeat.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenBeat.log
