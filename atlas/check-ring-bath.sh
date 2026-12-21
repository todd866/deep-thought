#!/bin/sh
set -eu
src=atlas/RingBath.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean atlas/RingSparse.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingBath." $2 }' "$src"
} | cloud-lean > .build/RingBath.log || { cat .build/RingBath.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingBath.log
