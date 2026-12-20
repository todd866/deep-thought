#!/bin/sh
set -eu
src=atlas/HighOrder.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' atlas/Temporal.lean
  sed '/^import Temporal$/d' atlas/Coupling.lean
  sed '/^import Coupling$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HighOrder." $2 }' "$src"
} | cloud-lean > .build/HighOrder.log || { cat .build/HighOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HighOrder.log
