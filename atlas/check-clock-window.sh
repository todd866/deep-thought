#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockWindow.lean
{
  echo 'import Mathlib'
  for name in ForwardClock ClockCompletion DyadicClock ClockRadius ClockMean ClockWindow; do
    sed '/^import /d' "atlas/$name.lean"
    echo
  done
  awk '/^theorem / { print "#print axioms DeepThought.ClockWindow." $2 }' "$src"
} | cloud-lean > .build/ClockWindow.log || { tail -70 .build/ClockWindow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockWindow.log
