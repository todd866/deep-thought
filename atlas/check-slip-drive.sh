#!/bin/sh
set -eu
src=atlas/SlipDrive.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 atlas/SlipHelpers.lean; tail -n +2 atlas/SlipSignal.lean; tail -n +2 atlas/SlipHistory.lean; tail -n +2 atlas/SlipSpread.lean; tail -n +2 atlas/SlipHandoff.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipDrive." $2 }' "$src"
} | cloud-lean > .build/SlipDrive.log || { cat .build/SlipDrive.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipDrive.log
