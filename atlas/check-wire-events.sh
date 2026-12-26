#!/bin/sh
set -eu
src=atlas/WireEvents.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  sed '/^import WireClock$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireEvents." $2 }' "$src"
} | cloud-lean > .build/WireEvents.log || { head -60 .build/WireEvents.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireEvents.log
