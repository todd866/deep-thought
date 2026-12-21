#!/bin/sh
set -eu
src=atlas/RingOracle.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean atlas/RingSparse.lean atlas/RingBath.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingOracle." $2 }' "$src"
} | cloud-lean > .build/RingOracle.log || { cat .build/RingOracle.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingOracle.log
