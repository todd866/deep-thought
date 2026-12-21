#!/bin/sh
set -eu
src=atlas/PortTour.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PortTour." $2 }' "$src"
} | cloud-lean > .build/PortTour.log || { cat .build/PortTour.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PortTour.log
