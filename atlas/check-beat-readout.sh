#!/bin/sh
set -eu
src=atlas/BeatReadout.lean
mkdir -p .build
{
  cat atlas/BeatBarrier.lean; sed "/^import /d" atlas/BeatThermal.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BeatReadout." $2 }' "$src"
} | cloud-lean > .build/BeatReadout.log || { cat .build/BeatReadout.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BeatReadout.log
