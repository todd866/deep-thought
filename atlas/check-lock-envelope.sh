#!/bin/sh
set -eu
src=atlas/LockEnvelope.lean
mkdir -p .build
{
  cat atlas/LockTail.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LockEnvelope." $2 }' "$src"
} | cloud-lean > .build/LockEnvelope.log || { head -45 .build/LockEnvelope.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LockEnvelope.log
