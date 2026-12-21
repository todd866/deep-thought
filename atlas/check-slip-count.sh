#!/bin/sh
set -eu
src=atlas/SlipCount.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 atlas/SlipHelpers.lean; tail -n +2 atlas/SlipSignal.lean; tail -n +2 atlas/SlipHistory.lean; tail -n +2 atlas/SlipSpread.lean; tail -n +2 atlas/SlipHandoff.lean; tail -n +2 atlas/SlipDrive.lean; tail -n +2 atlas/SlipRotor.lean; tail -n +2 atlas/SlipDelay.lean; tail -n +2 atlas/SlipCoupled.lean; tail -n +2 atlas/SlipCascade.lean; tail -n +2 atlas/SlipTransit.lean; tail -n +2 atlas/SlipReslice.lean; tail -n +2 atlas/SlipJunction.lean; tail -n +2 atlas/SlipFeedback.lean; tail -n +2 atlas/SlipDouble.lean; tail -n +2 atlas/SlipStrobe.lean; tail -n +2 atlas/SlipPalette.lean; tail -n +2 atlas/SlipOpenLoop.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipCount." $2 }' "$src"
} | cloud-lean > .build/SlipCount.log || { cat .build/SlipCount.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipCount.log
