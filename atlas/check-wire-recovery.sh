#!/bin/sh
set -eu
src=atlas/WireRecovery.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  sed '/^import WireClock$/d' atlas/WireEvents.lean
  sed '/^import WireEvents$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireRecovery." $2 }' "$src"
} | cloud-lean > .build/WireRecovery.log || { head -60 .build/WireRecovery.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireRecovery.log
