#!/bin/sh
set -eu
src=atlas/Temporal.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Temporal." $2 }' "$src"
} | cloud-lean > .build/Temporal.log || { cat .build/Temporal.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Temporal.log
