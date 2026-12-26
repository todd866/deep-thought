#!/bin/sh
set -eu
src=atlas/WireFlag.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  sed '/^import WireClock$/d' atlas/WireEvents.lean
  sed '/^import WireEvents$/d' atlas/WireRecovery.lean
  sed '/^import WireRecovery$/d' atlas/WireLag.lean
  sed '/^import WireLag$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireFlag." $2 }' "$src"
} | cloud-lean > .build/WireFlag.log || { head -60 .build/WireFlag.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireFlag.log
