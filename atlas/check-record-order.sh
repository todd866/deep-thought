#!/bin/sh
set -eu
src=atlas/RecordOrder.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordOrder." $2 }' "$src"
} | cloud-lean > .build/RecordOrder.log || { tail -60 .build/RecordOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordOrder.log
