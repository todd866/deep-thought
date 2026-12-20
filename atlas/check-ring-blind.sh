#!/bin/sh
set -eu
src=atlas/RingBlind.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingBlind." $2 }' "$src"
} | cloud-lean > .build/RingBlind.log || { cat .build/RingBlind.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingBlind.log
