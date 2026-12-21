#!/bin/sh
set -eu
src=atlas/PhaseDeadline.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseDeadline." $2 }' "$src"
} | cloud-lean > .build/PhaseDeadline.log || { cat .build/PhaseDeadline.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseDeadline.log
