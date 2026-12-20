#!/bin/sh
set -eu
src=atlas/FisherInverse.lean
mkdir -p .build
{
  cat atlas/FisherLift.lean
  sed "/^import FisherLift$/d" atlas/GlobalFisher.lean
  sed "/^import GlobalFisher$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FisherInverse." $2 }' "$src"
} | cloud-lean > .build/FisherInverse.log || { cat .build/FisherInverse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FisherInverse.log
