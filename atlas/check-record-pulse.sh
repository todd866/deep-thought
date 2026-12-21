#!/bin/sh
set -eu
src=atlas/RecordPulse.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordPulse." $2 }' "$src"
} | cloud-lean > .build/RecordPulse.log || { tail -60 .build/RecordPulse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordPulse.log
