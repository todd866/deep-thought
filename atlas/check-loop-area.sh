#!/bin/sh
set -eu
src=atlas/LoopArea.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopArea." $2 }' "$src"
} | cloud-lean > .build/LoopArea.log || { cat .build/LoopArea.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopArea.log
