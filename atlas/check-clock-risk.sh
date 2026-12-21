#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockRisk.lean
{
  echo 'import Mathlib'
  for name in ForwardClock ClockCompletion DyadicClock ClockScale ClockRisk; do
    sed '/^import /d' "atlas/$name.lean"
    echo
  done
  awk '/^theorem / { print "#print axioms DeepThought.ClockRisk." $2 }' "$src"
} | cloud-lean > .build/ClockRisk.log || { tail -70 .build/ClockRisk.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockRisk.log
