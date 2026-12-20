#!/bin/sh
set -eu
src=atlas/PairSensor.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairSensor." $2 }' "$src"
} | cloud-lean > .build/PairSensor.log || { cat .build/PairSensor.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairSensor.log
