#!/bin/sh
set -eu
src=atlas/AgencyGap.lean
mkdir -p .build
{
  cat atlas/BlindRigidity.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AgencyGap." $2 }' "$src"
} | cloud-lean > .build/AgencyGap.log || { cat .build/AgencyGap.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AgencyGap.log
