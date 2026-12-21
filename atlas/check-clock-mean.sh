#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockMean.lean
{
  echo 'import Mathlib'
  for name in ForwardClock ClockCompletion DyadicClock ClockRadius ClockMean; do
    sed '/^import /d' "atlas/$name.lean"
    echo
  done
  awk '/^theorem / { print "#print axioms DeepThought.ClockMean." $2 }' "$src"
} | cloud-lean > .build/ClockMean.log || { tail -70 .build/ClockMean.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockMean.log
