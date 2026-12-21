#!/bin/sh
set -eu
src=atlas/RecordReuse.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/CollectiveRecord.lean atlas/RecordExchange.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordReuse." $2 }' "$src"
} | cloud-lean > .build/RecordReuse.log || { tail -60 .build/RecordReuse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordReuse.log
