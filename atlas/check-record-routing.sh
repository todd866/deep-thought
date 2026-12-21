#!/bin/sh
set -eu
src=atlas/RecordRouting.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordRouting." $2 }' "$src"
} | cloud-lean > .build/RecordRouting.log || { tail -60 .build/RecordRouting.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordRouting.log
