#!/bin/sh
set -eu
src=atlas/NamedProbe.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' atlas/Selector.lean
  sed '/^import Selector$/d' atlas/PairSensor.lean
  sed '/^import PairSensor$/d' atlas/TripleSensor.lean
  sed '/^import TripleSensor$/d' atlas/FourthBlind.lean
  sed '/^import FourthBlind$/d' atlas/PathFibre.lean
  sed '/^import FourthBlind$/d' atlas/LoopSensor.lean
  sed '/^import LoopSensor$/d; /^import PathFibre$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.NamedProbe." $2 }' "$src"
} | cloud-lean > .build/NamedProbe.log || { cat .build/NamedProbe.log; exit 1; }
python3 -B models/axioms.py "$src" .build/NamedProbe.log
