#!/bin/sh
set -eu
src=atlas/RecordExchange.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean; tail -n +2 atlas/CollectiveRecord.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordExchange." $2 }' "$src"
} | cloud-lean > .build/RecordExchange.log || { cat .build/RecordExchange.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordExchange.log
