#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlLearning.lean
{
  cat atlas/ControlReplay.lean; sed "/^import /d" atlas/ControlRecurrence.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlLearning." $2 }' "$src"
} | lean --stdin > .build/ControlLearning.log || { cat .build/ControlLearning.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlLearning.log
