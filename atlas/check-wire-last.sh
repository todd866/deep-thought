#!/bin/sh
set -eu
src=atlas/WireLast.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  for file in WireEvents WireRecovery WireLag WireDivisor WireLast; do
    sed '/^import /d' "atlas/$file.lean"
  done
  awk '/^theorem / { print "#print axioms DeepThought.WireLast." $2 }' "$src"
} | cloud-lean > .build/WireLast.log || { head -65 .build/WireLast.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireLast.log
