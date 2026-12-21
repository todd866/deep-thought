#!/bin/sh
set -eu
src=atlas/RecordSweep.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordSweep." $2 }' "$src"
} | cloud-lean > .build/RecordSweep.log || { tail -60 .build/RecordSweep.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordSweep.log
