#!/bin/sh
set -eu
src=atlas/PeerClock.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 atlas/SineClock.lean; tail -n +2 atlas/PhaseCrossing.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeerClock." $2 }' "$src"
} | cloud-lean > .build/PeerClock.log || { cat .build/PeerClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeerClock.log
