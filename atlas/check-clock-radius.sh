#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockRadius.lean
{
  echo 'import Mathlib'
  for name in ForwardClock ClockCompletion DyadicClock ClockRadius; do
    sed '/^import /d' "atlas/$name.lean"
    echo
  done
  awk '/^theorem / { print "#print axioms DeepThought.ClockRadius." $2 }' "$src"
} | cloud-lean > .build/ClockRadius.log || { tail -70 .build/ClockRadius.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockRadius.log
