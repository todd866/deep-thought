#!/bin/sh
set -eu
src=atlas/MarkRank.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MarkRank." $2 }' "$src"
} | cloud-lean > .build/MarkRank.log || { head -45 .build/MarkRank.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MarkRank.log
