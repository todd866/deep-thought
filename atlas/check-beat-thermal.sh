#!/bin/sh
set -eu
src=atlas/BeatThermal.lean
mkdir -p .build
{
  cat atlas/BeatBarrier.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BeatThermal." $2 }' "$src"
} | cloud-lean > .build/BeatThermal.log || { cat .build/BeatThermal.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BeatThermal.log
