#!/bin/sh
set -eu
src=atlas/BeatBlind.lean
mkdir -p .build
{
  cat atlas/BeatBarrier.lean; sed "/^import /d" atlas/BeatThermal.lean atlas/BeatReadout.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BeatBlind." $2 }' "$src"
} | cloud-lean > .build/BeatBlind.log || { cat .build/BeatBlind.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BeatBlind.log
