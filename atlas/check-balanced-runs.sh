#!/bin/sh
set -eu
src=atlas/BalancedRuns.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BalancedRuns." $2 }' "$src"
} | cloud-lean > .build/BalancedRuns.log || { head -45 .build/BalancedRuns.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BalancedRuns.log
