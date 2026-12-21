#!/bin/sh
set -eu
src=atlas/SlipDial.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 atlas/SlipGate.lean; tail -n +2 atlas/SlipThreshold.lean; tail -n +2 atlas/SlipHelpers.lean; tail -n +2 atlas/SlipSignal.lean; tail -n +2 atlas/SlipHistory.lean; tail -n +2 atlas/SlipSpread.lean; tail -n +2 atlas/SlipHandoff.lean; tail -n +2 atlas/SlipDrive.lean; tail -n +2 atlas/SlipRotor.lean; tail -n +2 atlas/SlipDelay.lean; tail -n +2 atlas/SlipCoupled.lean; tail -n +2 atlas/SlipCascade.lean; tail -n +2 atlas/SlipParity.lean; tail -n +2 atlas/SlipReturn.lean; tail -n +2 atlas/SlipDuplex.lean; tail -n +2 atlas/SlipWire.lean; tail -n +2 atlas/SlipWarm.lean; tail -n +2 atlas/SlipEvents.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipDial." $2 }' "$src"
} | cloud-lean > .build/SlipDial.log || { cat .build/SlipDial.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipDial.log
