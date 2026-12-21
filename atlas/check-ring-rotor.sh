#!/bin/sh
set -eu
src=atlas/RingRotor.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean atlas/RingSparse.lean atlas/RingBath.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingRotor." $2 }' "$src"
} | cloud-lean > .build/RingRotor.log || { cat .build/RingRotor.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingRotor.log
