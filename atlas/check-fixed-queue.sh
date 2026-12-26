#!/bin/sh
set -eu
src=atlas/FixedQueue.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FixedQueue." $2 }' "$src"
} | cloud-lean > .build/FixedQueue.log || { cat .build/FixedQueue.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FixedQueue.log
