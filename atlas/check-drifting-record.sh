#!/bin/sh
set -eu
src=atlas/DriftingRecord.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DriftingRecord." $2 }' "$src"
} | cloud-lean > .build/DriftingRecord.log || { cat .build/DriftingRecord.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DriftingRecord.log
