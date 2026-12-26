#!/bin/sh
set -eu
src=atlas/WireReversible.lean
mkdir -p .build
{
  cat atlas/WireClock.lean
  sed '/^import /d' atlas/BlankOrbit.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireReversible." $2 }' "$src"
} | cloud-lean > .build/WireReversible.log || { head -60 .build/WireReversible.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireReversible.log
