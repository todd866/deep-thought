#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/OpenAgency.lean
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OpenAgency." $2 }' "$src"
} | lean --stdin > .build/OpenAgency.log || { cat .build/OpenAgency.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OpenAgency.log
