#!/bin/sh
set -eu
src=atlas/RegisterVolume.lean
mkdir -p .build
{
  cat atlas/AnalogOverwrite.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RegisterVolume." $2 }' "$src"
} | cloud-lean > .build/RegisterVolume.log || { head -45 .build/RegisterVolume.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RegisterVolume.log
