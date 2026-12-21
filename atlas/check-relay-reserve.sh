#!/bin/sh
set -eu
src=atlas/RelayReserve.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RelayReserve." $2 }' "$src"
} | cloud-lean > .build/RelayReserve.log || { cat .build/RelayReserve.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RelayReserve.log
