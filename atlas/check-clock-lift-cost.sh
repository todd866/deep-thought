#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockLiftCost.lean
{
  echo 'import Mathlib'
  for name in ForwardClock ClockCompletion DyadicClock ClockLiftCost; do
    sed '/^import /d' "atlas/$name.lean"
    echo
  done
  awk '/^theorem / { print "#print axioms DeepThought.ClockLiftCost." $2 }' "$src"
} | cloud-lean > .build/ClockLiftCost.log || { tail -70 .build/ClockLiftCost.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockLiftCost.log
