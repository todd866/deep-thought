#!/bin/sh
set -eu
src=atlas/SinkClock.lean
mkdir -p .build
{
  cat atlas/HiddenTicks.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SinkClock." $2 }' "$src"
} | cloud-lean > .build/SinkClock.log || { cat .build/SinkClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SinkClock.log
