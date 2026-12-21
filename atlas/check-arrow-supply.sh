#!/bin/sh
set -eu
src=atlas/ArrowSupply.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowSupply." $2 }' "$src"
} | cloud-lean > .build/ArrowSupply.log || { tail -60 .build/ArrowSupply.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowSupply.log
