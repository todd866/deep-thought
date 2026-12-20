#!/bin/sh
set -eu
src=atlas/Occluded.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' atlas/Temporal.lean
  sed '/^import Temporal$/d' atlas/Coupling.lean
  sed '/^import Coupling$/d' atlas/HighOrder.lean
  sed '/^import HighOrder$/d' atlas/Trials.lean
  sed '/^import Trials$/d' atlas/SideBit.lean
  sed '/^import SideBit$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Occluded." $2 }' "$src"
} | cloud-lean > .build/Occluded.log || { cat .build/Occluded.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Occluded.log
