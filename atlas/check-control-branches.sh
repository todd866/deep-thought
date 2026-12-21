#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlBranches.lean
{
  cat atlas/ControlBudget.lean; sed "/^import /d" atlas/ControlReplay.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlBranches." $2 }' "$src"
} | lean --stdin > .build/ControlBranches.log || { cat .build/ControlBranches.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlBranches.log
