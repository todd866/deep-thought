#!/bin/sh
set -eu
src=atlas/ReferenceClock.lean
mkdir -p .build
{
  echo "import Mathlib"; cat atlas/PhaseReturn.lean; tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReferenceClock." $2 }' "$src"
} | cloud-lean > .build/ReferenceClock.log || { cat .build/ReferenceClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReferenceClock.log
