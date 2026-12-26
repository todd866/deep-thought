#!/bin/sh
set -eu
src=atlas/DiagonalRead.lean
mkdir -p .build
{
  cat atlas/TritRelay.lean
  tail -n +2 atlas/DriftingRecord.lean
  tail -n +3 atlas/TritInduction.lean
  tail -n +3 atlas/MidpointClock.lean
  tail -n +3 atlas/RelayStream.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DiagonalRead." $2 }' "$src"
} | cloud-lean > .build/DiagonalRead.log || { cat .build/DiagonalRead.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DiagonalRead.log
