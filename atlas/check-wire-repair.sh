#!/bin/sh
set -eu
src=atlas/WireRepair.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  for file in WireEvents WireRecovery WireLag WireFlag WireRaw BlankOrbit WireReversible WirePorts WireRepair; do
    sed '/^import /d' "atlas/$file.lean"
  done
  awk '/^theorem / { print "#print axioms DeepThought.WireRepair." $2 }' "$src"
} | cloud-lean > .build/WireRepair.log || { head -70 .build/WireRepair.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireRepair.log
