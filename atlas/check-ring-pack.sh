#!/bin/sh
set -eu
src=atlas/RingPack.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" atlas/RingDelay.lean atlas/RingBlind.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingPack." $2 }' "$src"
} | cloud-lean > .build/RingPack.log || { cat .build/RingPack.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingPack.log
