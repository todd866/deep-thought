#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ControlReplay.lean
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ControlReplay." $2 }' "$src"
} | lean --stdin > .build/ControlReplay.log || { cat .build/ControlReplay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ControlReplay.log
