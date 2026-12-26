#!/bin/sh
set -eu
src=atlas/HistoryTag.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HistoryTag." $2 }' "$src"
} | cloud-lean > .build/HistoryTag.log || { cat .build/HistoryTag.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HistoryTag.log
