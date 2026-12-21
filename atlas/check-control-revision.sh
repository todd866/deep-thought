#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlRevision.lean
{
  cat atlas/ControlReplay.lean; sed "/^import /d" atlas/ControlRecurrence.lean atlas/ControlLearning.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlRevision." $2 }' "$src"
} | lean --stdin > .build/ControlRevision.log || { cat .build/ControlRevision.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlRevision.log
