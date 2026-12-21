#!/bin/sh
set -eu
src=atlas/SilentVolume.lean
mkdir -p .build
{
  cat atlas/SilentShift.lean; tail -n +2 atlas/SilentPrecision.lean; tail -n +2 atlas/SilentCover.lean; tail -n +2 atlas/SilentMask.lean; tail -n +2 atlas/SilentBands.lean; tail -n +2 atlas/SilentGate.lean; tail -n +2 atlas/SilentStack.lean; tail -n +2 atlas/SilentMachine.lean; tail -n +2 atlas/SilentAutonomy.lean; tail -n +2 atlas/SilentRewind.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentVolume." $2 }' "$src"
} | cloud-lean > .build/SilentVolume.log || { cat .build/SilentVolume.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentVolume.log
