#!/bin/sh
set -eu
src=atlas/ResetRun.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ResetRun." $2 }' "$src"
} | cloud-lean > .build/ResetRun.log || { head -45 .build/ResetRun.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ResetRun.log
