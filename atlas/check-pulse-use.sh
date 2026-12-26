#!/bin/sh
set -eu
src=atlas/PulseUse.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean
  sed '/^import ExchangeRotor$/d' atlas/PulseWake.lean
  sed '/^import PulseWake$/d' atlas/PulseEcho.lean
  sed '/^import PulseEcho$/d' atlas/PulseDirection.lean
  sed '/^import PulseDirection$/d' atlas/PulseEnds.lean
  sed '/^import PulseEnds$/d' atlas/PulseRelay.lean
  sed '/^import PulseRelay$/d' atlas/PulseTrain.lean
  sed '/^import PulseTrain$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseUse." $2 }' "$src"
} | cloud-lean > .build/PulseUse.log || { head -70 .build/PulseUse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseUse.log
