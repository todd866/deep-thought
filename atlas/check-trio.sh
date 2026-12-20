#!/bin/sh
set -eu
src=atlas/Trio.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Trio." $2 }' "$src"
} | cloud-lean > .build/Trio.log || { cat .build/Trio.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Trio.log
