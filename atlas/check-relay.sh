#!/bin/sh
set -eu
src=atlas/Relay.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Relay." $2 }' "$src"
} | cloud-lean > .build/Relay.log || { cat .build/Relay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Relay.log
