#!/bin/sh
set -eu
src=atlas/RecordCapacity.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordCapacity." $2 }' "$src"
} | cloud-lean > .build/RecordCapacity.log || { cat .build/RecordCapacity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordCapacity.log
