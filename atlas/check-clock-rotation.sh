#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockRotation.lean
{
  cat atlas/TravellingClock.lean
  tail -n +2 atlas/ClockArray.lean
  tail -n +2 atlas/ClockGeometry.lean
  tail -n +2 atlas/ClockFeedback.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockRotation." $2 }' "$src"
} | lean --stdin > .build/ClockRotation.log || { cat .build/ClockRotation.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockRotation.log
