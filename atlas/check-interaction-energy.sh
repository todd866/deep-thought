#!/bin/sh
set -eu
src=atlas/InteractionEnergy.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.InteractionEnergy." $2 }' "$src"
} | cloud-lean > .build/InteractionEnergy.log || { cat .build/InteractionEnergy.log; exit 1; }
python3 -B models/axioms.py "$src" .build/InteractionEnergy.log
