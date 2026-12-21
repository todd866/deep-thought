#!/bin/sh
set -eu
src=atlas/RouteCalibration.lean
mkdir -p .build
{
  cat atlas/HiddenCurrent.lean; sed "/^import /d" atlas/ParityCurrent.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RouteCalibration." $2 }' "$src"
} | cloud-lean > .build/RouteCalibration.log || { cat .build/RouteCalibration.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RouteCalibration.log
