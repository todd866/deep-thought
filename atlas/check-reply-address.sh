#!/bin/sh
set -eu
src=atlas/ReplyAddress.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReplyAddress." $2 }' "$src"
} | cloud-lean > .build/ReplyAddress.log || { cat .build/ReplyAddress.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReplyAddress.log
