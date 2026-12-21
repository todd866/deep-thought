#!/bin/sh
set -eu
src=atlas/RingRate.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean atlas/RingSparse.lean atlas/RingBath.lean atlas/RingRotor.lean atlas/RingCriterion.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingRate." $2 }' "$src"
} | cloud-lean > .build/RingRate.log || { cat .build/RingRate.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingRate.log
