#!/bin/sh
set -eu
src=atlas/MatchedDelay.lean
mkdir -p .build
{
  cat atlas/TritRelay.lean
  tail -n +2 atlas/DriftingRecord.lean
  tail -n +3 atlas/TritInduction.lean
  tail -n +3 atlas/MidpointClock.lean
  tail -n +3 atlas/RelayStream.lean
  tail -n +2 atlas/DiagonalRead.lean
  tail -n +2 atlas/TwoMarks.lean
  tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MatchedDelay." $2 }' "$src"
} | cloud-lean > .build/MatchedDelay.log || { cat .build/MatchedDelay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MatchedDelay.log
