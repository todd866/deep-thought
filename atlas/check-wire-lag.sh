#!/bin/sh
set -eu
src=atlas/WireLag.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  sed '/^import WireClock$/d' atlas/WireEvents.lean
  sed '/^import WireEvents$/d' atlas/WireRecovery.lean
  sed '/^import WireRecovery$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireLag." $2 }' "$src"
} | cloud-lean > .build/WireLag.log || { head -60 .build/WireLag.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireLag.log
