#!/bin/sh
set -eu
src=atlas/DialHistory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DialHistory." $2 }' "$src"
} | cloud-lean > .build/DialHistory.log || { head -45 .build/DialHistory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DialHistory.log
