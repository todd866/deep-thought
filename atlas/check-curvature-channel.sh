#!/bin/sh
set -eu
src=atlas/CurvatureChannel.lean
mkdir -p .build
{
  cat atlas/FisherLift.lean
  sed "/^import FisherLift$/d" atlas/GlobalFisher.lean
  sed "/^import GlobalFisher$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CurvatureChannel." $2 }' "$src"
} | cloud-lean > .build/CurvatureChannel.log || { cat .build/CurvatureChannel.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CurvatureChannel.log
