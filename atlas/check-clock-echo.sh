#!/bin/sh
set -eu
src=atlas/ClockEcho.lean
mkdir -p .build
{
  cat atlas/TritRelay.lean
  tail -n +2 atlas/DriftingRecord.lean
  tail -n +3 atlas/TritInduction.lean
  tail -n +3 atlas/MidpointClock.lean
  tail -n +3 atlas/RelayStream.lean
  tail -n +2 atlas/DiagonalRead.lean
  tail -n +2 atlas/TwoMarks.lean
  tail -n +3 atlas/MatchedDelay.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockEcho." $2 }' "$src"
} | cloud-lean > .build/ClockEcho.log || { cat .build/ClockEcho.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockEcho.log
