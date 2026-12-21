#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockFeedback.lean
{
  cat atlas/TravellingClock.lean
  tail -n +2 atlas/ClockArray.lean
  tail -n +2 atlas/ClockGeometry.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockFeedback." $2 }' "$src"
} | lean --stdin > .build/ClockFeedback.log || { cat .build/ClockFeedback.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockFeedback.log
