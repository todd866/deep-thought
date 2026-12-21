#!/bin/sh
set -eu
src=atlas/RingCriterion.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean atlas/RingSparse.lean atlas/RingBath.lean atlas/RingRotor.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingCriterion." $2 }' "$src"
} | cloud-lean > .build/RingCriterion.log || { cat .build/RingCriterion.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingCriterion.log
