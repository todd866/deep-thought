#!/bin/sh
set -eu
src=atlas/OrderArrow.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/RecordOrder.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrderArrow." $2 }' "$src"
} | cloud-lean > .build/OrderArrow.log || { tail -60 .build/OrderArrow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrderArrow.log
