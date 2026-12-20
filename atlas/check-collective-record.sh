#!/bin/sh
set -eu
src=atlas/CollectiveRecord.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CollectiveRecord." $2 }' "$src"
} | cloud-lean > .build/CollectiveRecord.log || { cat .build/CollectiveRecord.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CollectiveRecord.log
