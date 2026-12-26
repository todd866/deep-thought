#!/bin/sh
set -eu
src=atlas/TimeDirection.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean atlas/FixedQueue.lean atlas/QueueBridge.lean atlas/Interleaving.lean atlas/CircularOrder.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TimeDirection." $2 }' "$src"
} | cloud-lean > .build/TimeDirection.log || { cat .build/TimeDirection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TimeDirection.log
