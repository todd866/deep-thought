#!/bin/sh
set -eu
src=atlas/WireRaw.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  sed '/^import WireClock$/d' atlas/WireEvents.lean
  sed '/^import WireEvents$/d' atlas/WireRecovery.lean
  sed '/^import WireRecovery$/d' atlas/WireLag.lean
  sed '/^import WireLag$/d' atlas/WireFlag.lean
  sed '/^import WireFlag$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireRaw." $2 }' "$src"
} | cloud-lean > .build/WireRaw.log || { head -60 .build/WireRaw.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireRaw.log
