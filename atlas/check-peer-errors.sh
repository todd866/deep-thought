#!/bin/sh
set -eu
src=atlas/PeerErrors.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 atlas/SineClock.lean; tail -n +2 atlas/PhaseCrossing.lean; tail -n +2 atlas/PeerClock.lean; tail -n +2 atlas/PeerFibres.lean; tail -n +2 atlas/PeerProbe.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeerErrors." $2 }' "$src"
} | cloud-lean > .build/PeerErrors.log || { cat .build/PeerErrors.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeerErrors.log
