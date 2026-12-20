#!/bin/sh
set -eu
src=atlas/Rate.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Rate." $2 }' "$src"
} | cloud-lean > .build/Rate.log || { cat .build/Rate.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Rate.log
