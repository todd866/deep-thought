#!/bin/sh
set -eu
src=atlas/Coupling.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' atlas/Temporal.lean
  sed '/^import Temporal$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Coupling." $2 }' "$src"
} | cloud-lean > .build/Coupling.log || { cat .build/Coupling.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Coupling.log
