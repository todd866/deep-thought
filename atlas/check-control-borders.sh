#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlBorders.lean
{
  cat atlas/ControlBudget.lean; sed "/^import /d" atlas/ControlReplay.lean atlas/ControlBranches.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlBorders." $2 }' "$src"
} | lean --stdin > .build/ControlBorders.log || { cat .build/ControlBorders.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlBorders.log
