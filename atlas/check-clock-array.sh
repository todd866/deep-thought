#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockArray.lean
{
  cat atlas/TravellingClock.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockArray." $2 }' "$src"
} | lean --stdin > .build/ClockArray.log || { cat .build/ClockArray.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockArray.log
