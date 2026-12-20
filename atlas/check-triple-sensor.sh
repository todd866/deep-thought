#!/bin/sh
set -eu
src=atlas/TripleSensor.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' atlas/PairSensor.lean
  sed '/^import PairSensor$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TripleSensor." $2 }' "$src"
} | cloud-lean > .build/TripleSensor.log || { cat .build/TripleSensor.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TripleSensor.log
