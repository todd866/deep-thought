#!/bin/sh
set -eu
src=atlas/Partition.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import SlipSchedule$/d' atlas/Trio.lean
  sed '/^import Trio$/d' atlas/Rate.lean
  sed '/^import Rate$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Partition." $2 }' "$src"
} | cloud-lean > .build/Partition.log || { cat .build/Partition.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Partition.log
