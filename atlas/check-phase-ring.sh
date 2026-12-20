#!/bin/sh
set -eu
src=atlas/PhaseRing.lean
mkdir -p .build
{
  cat atlas/PhaseSwitch.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseRing." $2 }' "$src"
} | cloud-lean > .build/PhaseRing.log || { cat .build/PhaseRing.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseRing.log
