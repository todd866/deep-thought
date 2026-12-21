#!/bin/sh
set -eu
src=atlas/RingCone.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean atlas/RingSparse.lean atlas/RingBath.lean atlas/RingRotor.lean atlas/RingCriterion.lean atlas/RingRate.lean atlas/RingPulse.lean atlas/RingAsync.lean atlas/RingCut.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingCone." $2 }' "$src"
} | cloud-lean > .build/RingCone.log || { cat .build/RingCone.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingCone.log
