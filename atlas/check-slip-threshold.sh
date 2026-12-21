#!/bin/sh
set -eu
src=atlas/SlipThreshold.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipThreshold." $2 }' "$src"
} | cloud-lean > .build/SlipThreshold.log || { cat .build/SlipThreshold.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipThreshold.log
