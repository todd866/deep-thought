#!/bin/sh
set -eu
src=atlas/VisibleGibbs.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean atlas/FixedQueue.lean atlas/QueueBridge.lean atlas/Interleaving.lean atlas/CircularOrder.lean atlas/TimeDirection.lean atlas/HiddenCurrent.lean atlas/ParityCurrent.lean atlas/ParityRigidity.lean atlas/HiddenDirection.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.VisibleGibbs." $2 }' "$src"
} | cloud-lean > .build/VisibleGibbs.log || { cat .build/VisibleGibbs.log; exit 1; }
python3 -B models/axioms.py "$src" .build/VisibleGibbs.log
