#!/bin/sh
set -eu
src=atlas/FisherLift.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FisherLift." $2 }' "$src"
} | cloud-lean > .build/FisherLift.log || { cat .build/FisherLift.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FisherLift.log
