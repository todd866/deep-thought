#!/bin/sh
set -eu
src=atlas/PeakReserve.lean
mkdir -p .build
{
  cat atlas/PeakMemory.lean
  tail -n +2 atlas/PeakCapacity.lean
  tail -n +2 atlas/PeakStarts.lean
  tail -n +2 atlas/RecordDivergence.lean
  tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeakReserve." $2 }' "$src"
} | cloud-lean > .build/PeakReserve.log || { cat .build/PeakReserve.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeakReserve.log
