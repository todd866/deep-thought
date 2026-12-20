#!/bin/sh
set -eu
src=atlas/RecordRecovery.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordRecovery." $2 }' "$src"
} | cloud-lean > .build/RecordRecovery.log || { cat .build/RecordRecovery.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordRecovery.log
