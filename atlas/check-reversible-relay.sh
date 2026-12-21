#!/bin/sh
set -eu
src=atlas/ReversibleRelay.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReversibleRelay." $2 }' "$src"
} | cloud-lean > .build/ReversibleRelay.log || { cat .build/ReversibleRelay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReversibleRelay.log
