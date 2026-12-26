#!/bin/sh
set -eu
src=atlas/TritRelay.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TritRelay." $2 }' "$src"
} | cloud-lean > .build/TritRelay.log || { cat .build/TritRelay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TritRelay.log
