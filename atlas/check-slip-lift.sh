#!/bin/sh
set -eu
src=atlas/SlipLift.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipLift." $2 }' "$src"
} | cloud-lean > .build/SlipLift.log || { cat .build/SlipLift.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipLift.log
