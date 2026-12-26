#!/bin/sh
set -eu
src=atlas/RecordRank.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordRank." $2 }' "$src"
} | cloud-lean > .build/RecordRank.log || { head -45 .build/RecordRank.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordRank.log
