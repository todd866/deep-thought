#!/bin/sh
set -eu
src=atlas/Selector.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Selector." $2 }' "$src"
} | cloud-lean > .build/Selector.log || { cat .build/Selector.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Selector.log
