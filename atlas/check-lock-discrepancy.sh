#!/bin/sh
set -eu
src=atlas/LockDiscrepancy.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LockDiscrepancy." $2 }' "$src"
} | cloud-lean > .build/LockDiscrepancy.log || { head -45 .build/LockDiscrepancy.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LockDiscrepancy.log
