#!/bin/sh
set -eu
src=atlas/PhaseArchive.lean
mkdir -p .build
{
  cat atlas/PeakMemory.lean
  tail -n +2 atlas/PeakCapacity.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseArchive." $2 }' "$src"
} | cloud-lean > .build/PhaseArchive.log || { cat .build/PhaseArchive.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseArchive.log
