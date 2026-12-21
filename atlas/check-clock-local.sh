#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockLocal.lean
{
  echo 'import Mathlib'
  for name in ForwardClock ClockCompletion DyadicClock ClockRadius ClockMean ClockWindow ClockMinimax ClockLocal; do
    sed '/^import /d' "atlas/$name.lean"
    echo
  done
  awk '/^theorem / { print "#print axioms DeepThought.ClockLocal." $2 }' "$src"
} | cloud-lean > .build/ClockLocal.log || { tail -70 .build/ClockLocal.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockLocal.log
