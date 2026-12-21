#!/bin/sh
set -eu
src=atlas/SlipSignal.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 atlas/SlipHelpers.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipSignal." $2 }' "$src"
} | cloud-lean > .build/SlipSignal.log || { cat .build/SlipSignal.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipSignal.log
