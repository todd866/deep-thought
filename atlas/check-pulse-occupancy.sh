#!/bin/sh
set -eu
src=atlas/PulseOccupancy.lean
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
  sed '/^import PulseTrain$/d' atlas/PulseUse.lean
  sed '/^import Mathlib$/d' atlas/WireClock.lean
  sed '/^import PulseUse$/d; /^import WireClock$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseOccupancy." $2 }' "$src"
} | cloud-lean > .build/PulseOccupancy.log || { head -70 .build/PulseOccupancy.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseOccupancy.log
