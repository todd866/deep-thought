#!/bin/sh
set -eu
src=atlas/RingNoise.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingNoise." $2 }' "$src"
} | cloud-lean > .build/RingNoise.log || { cat .build/RingNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingNoise.log
