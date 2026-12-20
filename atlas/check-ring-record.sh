#!/bin/sh
set -eu
src=atlas/RingRecord.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingRecord." $2 }' "$src"
} | cloud-lean > .build/RingRecord.log || { cat .build/RingRecord.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingRecord.log
