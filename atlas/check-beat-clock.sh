#!/bin/sh
set -eu
src=atlas/BeatClock.lean
mkdir -p .build
{
  echo "import Mathlib"; cat atlas/PhaseReturn.lean; tail -n +3 atlas/ReferenceClock.lean; tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BeatClock." $2 }' "$src"
} | cloud-lean > .build/BeatClock.log || { cat .build/BeatClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BeatClock.log
