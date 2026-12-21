#!/bin/sh
set -eu
src=atlas/SlipHistory.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 atlas/SlipHelpers.lean; tail -n +2 atlas/SlipSignal.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipHistory." $2 }' "$src"
} | cloud-lean > .build/SlipHistory.log || { cat .build/SlipHistory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipHistory.log
