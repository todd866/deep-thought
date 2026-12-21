#!/bin/sh
set -eu
src=atlas/SilentAutonomy.lean
mkdir -p .build
{
  cat atlas/SilentShift.lean; tail -n +2 atlas/SilentPrecision.lean; tail -n +2 atlas/SilentCover.lean; tail -n +2 atlas/SilentMask.lean; tail -n +2 atlas/SilentBands.lean; tail -n +2 atlas/SilentGate.lean; tail -n +2 atlas/SilentStack.lean; tail -n +2 atlas/SilentMachine.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentAutonomy." $2 }' "$src"
} | cloud-lean > .build/SilentAutonomy.log || { cat .build/SilentAutonomy.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentAutonomy.log
