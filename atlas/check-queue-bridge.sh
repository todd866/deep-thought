#!/bin/sh
set -eu
src=atlas/QueueBridge.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean atlas/FixedQueue.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.QueueBridge." $2 }' "$src"
} | cloud-lean > .build/QueueBridge.log || { cat .build/QueueBridge.log; exit 1; }
python3 -B models/axioms.py "$src" .build/QueueBridge.log
