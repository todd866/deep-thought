#!/bin/sh
set -eu
src=atlas/WireLift.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  for file in WireEvents WireRecovery WireLag WireFlag WireRaw BlankOrbit WireReversible WirePorts WireLift; do
    sed '/^import /d' "atlas/$file.lean"
  done
  awk '/^theorem / { print "#print axioms DeepThought.WireLift." $2 }' "$src"
} | cloud-lean > .build/WireLift.log || { head -70 .build/WireLift.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireLift.log
