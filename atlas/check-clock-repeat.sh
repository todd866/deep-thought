#!/bin/sh
set -eu
src=atlas/ClockRepeat.lean
mkdir -p .build
{
  cat atlas/GraphDephase.lean
  sed '/^import /d' atlas/TransferPurity.lean atlas/MasterFlow.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockRepeat." $2 }' "$src"
} | cloud-lean > .build/ClockRepeat.log || { cat .build/ClockRepeat.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockRepeat.log
