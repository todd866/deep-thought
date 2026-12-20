#!/bin/sh
set -eu
src=atlas/GlobalFisher.lean
mkdir -p .build
{
  cat atlas/FisherLift.lean
  sed "/^import FisherLift$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GlobalFisher." $2 }' "$src"
} | cloud-lean > .build/GlobalFisher.log || { cat .build/GlobalFisher.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GlobalFisher.log
