#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockMinimax.lean
{
  echo 'import Mathlib'
  for name in ForwardClock ClockCompletion DyadicClock ClockRadius ClockMean ClockWindow ClockMinimax; do
    sed '/^import /d' "atlas/$name.lean"
    echo
  done
  awk '/^theorem / { print "#print axioms DeepThought.ClockMinimax." $2 }' "$src"
} | cloud-lean > .build/ClockMinimax.log || { tail -70 .build/ClockMinimax.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockMinimax.log
