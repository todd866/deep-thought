#!/bin/sh
set -eu
src=atlas/OrderTransfer.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean atlas/FixedQueue.lean atlas/QueueBridge.lean atlas/Interleaving.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrderTransfer." $2 }' "$src"
} | cloud-lean > .build/OrderTransfer.log || { cat .build/OrderTransfer.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrderTransfer.log
