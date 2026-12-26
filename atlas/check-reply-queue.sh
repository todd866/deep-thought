#!/bin/sh
set -eu
src=atlas/ReplyQueue.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReplyQueue." $2 }' "$src"
} | cloud-lean > .build/ReplyQueue.log || { cat .build/ReplyQueue.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReplyQueue.log
