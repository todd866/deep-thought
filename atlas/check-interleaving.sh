#!/bin/sh
set -eu
src=atlas/Interleaving.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean atlas/FixedQueue.lean atlas/QueueBridge.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Interleaving." $2 }' "$src"
} | cloud-lean > .build/Interleaving.log || { cat .build/Interleaving.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Interleaving.log
