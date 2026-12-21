#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ForwardClock.lean
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ForwardClock." $2 }' "$src"
} | lean --stdin > .build/ForwardClock.log || { cat .build/ForwardClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ForwardClock.log
