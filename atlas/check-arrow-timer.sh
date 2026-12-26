#!/bin/sh
set -eu
src=atlas/ArrowTimer.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowTimer." $2 }' "$src"
} | cloud-lean > .build/ArrowTimer.log || { head -45 .build/ArrowTimer.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowTimer.log
