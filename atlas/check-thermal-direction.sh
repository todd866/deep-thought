#!/bin/sh
set -eu
src=atlas/ThermalDirection.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/ReplyAddress.lean atlas/HistoryTag.lean atlas/HiddenQueue.lean atlas/FixedQueue.lean atlas/QueueBridge.lean atlas/Interleaving.lean atlas/CircularOrder.lean atlas/TimeDirection.lean atlas/DirectionOdds.lean atlas/LoopPreference.lean atlas/BiasPower.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ThermalDirection." $2 }' "$src"
} | cloud-lean > .build/ThermalDirection.log || { cat .build/ThermalDirection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ThermalDirection.log
