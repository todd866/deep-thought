#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockScale.lean
{
  cat atlas/ForwardClock.lean
  tail -n +2 atlas/ClockCompletion.lean
  tail -n +2 atlas/DyadicClock.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockScale." $2 }' "$src"
} | lean --stdin > .build/ClockScale.log || { cat .build/ClockScale.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockScale.log
