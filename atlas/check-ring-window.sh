#!/bin/sh
set -eu
src=atlas/RingWindow.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean atlas/RingPack.lean atlas/RingNoise.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingWindow." $2 }' "$src"
} | cloud-lean > .build/RingWindow.log || { cat .build/RingWindow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingWindow.log
