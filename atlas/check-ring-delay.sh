#!/bin/sh
set -eu
src=atlas/RingDelay.lean
mkdir -p .build
{
  cat atlas/RingRelax.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RingDelay." $2 }' "$src"
} | cloud-lean > .build/RingDelay.log || { cat .build/RingDelay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RingDelay.log
