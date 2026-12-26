#!/bin/sh
set -eu
src=atlas/QueueLaw.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.QueueLaw." $2 }' "$src"
} | cloud-lean > .build/QueueLaw.log || { cat .build/QueueLaw.log; exit 1; }
python3 -B models/axioms.py "$src" .build/QueueLaw.log
