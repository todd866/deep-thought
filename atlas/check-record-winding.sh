#!/bin/sh
set -eu
src=atlas/RecordWinding.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordWinding." $2 }' "$src"
} | cloud-lean > .build/RecordWinding.log || { head -45 .build/RecordWinding.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordWinding.log
