#!/bin/sh
set -eu
src=atlas/LoopSensor.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' atlas/PairSensor.lean
  sed '/^import PairSensor$/d' atlas/TripleSensor.lean
  sed '/^import TripleSensor$/d' atlas/FourthBlind.lean
  sed '/^import FourthBlind$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopSensor." $2 }' "$src"
} | cloud-lean > .build/LoopSensor.log || { cat .build/LoopSensor.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopSensor.log
