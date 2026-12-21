#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlSplit.lean
{
  cat atlas/ControlBudget.lean; sed "/^import /d" atlas/ControlReplay.lean atlas/ControlBranches.lean atlas/ControlBorders.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlSplit." $2 }' "$src"
} | lean --stdin > .build/ControlSplit.log || { cat .build/ControlSplit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlSplit.log
