#!/bin/sh
set -eu
src=atlas/PhaseRun.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseRun." $2 }' "$src"
} | cloud-lean > .build/PhaseRun.log || { head -45 .build/PhaseRun.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseRun.log
