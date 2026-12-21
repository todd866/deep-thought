#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlRecurrence.lean
{
  cat atlas/ControlReplay.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlRecurrence." $2 }' "$src"
} | lean --stdin > .build/ControlRecurrence.log || { cat .build/ControlRecurrence.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlRecurrence.log
