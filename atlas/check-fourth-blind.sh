#!/bin/sh
set -eu
src=atlas/FourthBlind.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' atlas/PairSensor.lean
  sed '/^import PairSensor$/d' atlas/TripleSensor.lean
  sed '/^import TripleSensor$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FourthBlind." $2 }' "$src"
} | cloud-lean > .build/FourthBlind.log || { cat .build/FourthBlind.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FourthBlind.log
