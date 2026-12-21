#!/bin/sh
set -eu
src=atlas/SlipSpread.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 atlas/SlipHelpers.lean; tail -n +2 atlas/SlipSignal.lean; tail -n +2 atlas/SlipHistory.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipSpread." $2 }' "$src"
} | cloud-lean > .build/SlipSpread.log || { cat .build/SlipSpread.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipSpread.log
