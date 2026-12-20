#!/bin/sh
set -eu
src=atlas/PhaseSwitch.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseSwitch." $2 }' "$src"
} | cloud-lean > .build/PhaseSwitch.log || { cat .build/PhaseSwitch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseSwitch.log
