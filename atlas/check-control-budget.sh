#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlBudget.lean
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlBudget." $2 }' "$src"
} | lean --stdin > .build/ControlBudget.log || { cat .build/ControlBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlBudget.log
