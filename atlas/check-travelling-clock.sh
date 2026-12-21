#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/TravellingClock.lean
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TravellingClock." $2 }' "$src"
} | lean --stdin > .build/TravellingClock.log || { cat .build/TravellingClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TravellingClock.log
