#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/DyadicClock.lean
{
  cat atlas/ForwardClock.lean
  tail -n +2 atlas/ClockCompletion.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DyadicClock." $2 }' "$src"
} | lean --stdin > .build/DyadicClock.log || { cat .build/DyadicClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DyadicClock.log
