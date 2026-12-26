#!/bin/sh
set -eu
src=atlas/TowerJoint.lean
mkdir -p .build
{
  cat atlas/TowerTolerance.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TowerJoint." $2 }' "$src"
} | cloud-lean > .build/TowerJoint.log || { head -45 .build/TowerJoint.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TowerJoint.log
