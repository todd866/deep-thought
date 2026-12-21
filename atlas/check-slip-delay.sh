#!/bin/sh
set -eu
src=atlas/SlipDelay.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 atlas/SlipHelpers.lean; tail -n +2 atlas/SlipSignal.lean; tail -n +2 atlas/SlipHistory.lean; tail -n +2 atlas/SlipSpread.lean; tail -n +2 atlas/SlipHandoff.lean; tail -n +2 atlas/SlipDrive.lean; tail -n +2 atlas/SlipRotor.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipDelay." $2 }' "$src"
} | cloud-lean > .build/SlipDelay.log || { cat .build/SlipDelay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipDelay.log
