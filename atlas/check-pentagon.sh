#!/bin/sh
set -eu
src=atlas/Pentagon.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Relay$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Pentagon." $2 }' "$src"
} | cloud-lean > .build/Pentagon.log || { cat .build/Pentagon.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Pentagon.log
