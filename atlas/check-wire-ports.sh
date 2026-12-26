#!/bin/sh
set -eu
src=atlas/WirePorts.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  for file in WireEvents WireRecovery WireLag WireFlag WireRaw BlankOrbit WireReversible WirePorts; do
    sed '/^import /d' "atlas/$file.lean"
  done
  awk '/^theorem / { print "#print axioms DeepThought.WirePorts." $2 }' "$src"
} | cloud-lean > .build/WirePorts.log || { head -70 .build/WirePorts.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WirePorts.log
