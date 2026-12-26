#!/bin/sh
set -eu
src=atlas/DirectionOdds.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean atlas/FixedQueue.lean atlas/QueueBridge.lean atlas/Interleaving.lean atlas/CircularOrder.lean atlas/TimeDirection.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DirectionOdds." $2 }' "$src"
} | cloud-lean > .build/DirectionOdds.log || { cat .build/DirectionOdds.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DirectionOdds.log
