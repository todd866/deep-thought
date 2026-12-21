#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ClockGeometry.lean
{
  cat atlas/TravellingClock.lean
  tail -n +2 atlas/ClockArray.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockGeometry." $2 }' "$src"
} | lean --stdin > .build/ClockGeometry.log || { cat .build/ClockGeometry.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockGeometry.log
