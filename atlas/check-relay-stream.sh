#!/bin/sh
set -eu
src=atlas/RelayStream.lean
mkdir -p .build
{
  cat atlas/TritRelay.lean
  tail -n +2 atlas/DriftingRecord.lean
  tail -n +3 atlas/TritInduction.lean
  tail -n +3 atlas/MidpointClock.lean
  tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RelayStream." $2 }' "$src"
} | cloud-lean > .build/RelayStream.log || { cat .build/RelayStream.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RelayStream.log
