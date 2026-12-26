#!/bin/sh
set -eu
src=atlas/UnknownStep.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.UnknownStep." $2 }' "$src"
} | cloud-lean > .build/UnknownStep.log || { cat .build/UnknownStep.log; exit 1; }
python3 -B models/axioms.py "$src" .build/UnknownStep.log
