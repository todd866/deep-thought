#!/bin/sh
set -eu
src=atlas/RegisterEcho.lean
mkdir -p .build
{
  cat atlas/AnalogOverwrite.lean
  tail -n +2 atlas/RegisterVolume.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RegisterEcho." $2 }' "$src"
} | cloud-lean > .build/RegisterEcho.log || { head -45 .build/RegisterEcho.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RegisterEcho.log
