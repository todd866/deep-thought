#!/bin/sh
set -eu
src=atlas/RingCut.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean atlas/RingSparse.lean atlas/RingBath.lean atlas/RingRotor.lean atlas/RingCriterion.lean atlas/RingRate.lean atlas/RingPulse.lean atlas/RingAsync.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingCut." $2 }' "$src"
} | cloud-lean > .build/RingCut.log || { cat .build/RingCut.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingCut.log
