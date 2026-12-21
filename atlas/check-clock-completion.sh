#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockCompletion.lean
{
  cat atlas/ForwardClock.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockCompletion." $2 }' "$src"
} | lean --stdin > .build/ClockCompletion.log || { cat .build/ClockCompletion.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockCompletion.log
