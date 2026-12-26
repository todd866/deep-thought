#!/bin/sh
set -eu
src=atlas/HiddenQueue.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenQueue." $2 }' "$src"
} | cloud-lean > .build/HiddenQueue.log || { cat .build/HiddenQueue.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenQueue.log
