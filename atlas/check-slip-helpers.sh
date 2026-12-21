#!/bin/sh
set -eu
src=atlas/SlipHelpers.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipHelpers." $2 }' "$src"
} | cloud-lean > .build/SlipHelpers.log || { cat .build/SlipHelpers.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipHelpers.log
