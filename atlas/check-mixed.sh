#!/bin/sh
set -eu
src=atlas/Mixed.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Relay.lean
  sed '/^import Trio$/d' atlas/Rate.lean
  sed '/^import Relay Rate$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Mixed." $2 }' "$src"
} | cloud-lean > .build/Mixed.log || { cat .build/Mixed.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Mixed.log
