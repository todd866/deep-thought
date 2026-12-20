#!/bin/sh
set -eu
src=atlas/RigidGeometry.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import CurvatureTable$/d" atlas/CurvatureCost.lean
  sed "/^import NormalBudget$/d; /^import CurvatureCost$/d" atlas/FullCurvature.lean
  sed "/^import FullCurvature$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RigidGeometry." $2 }' "$src"
} | cloud-lean > .build/RigidGeometry.log || { cat .build/RigidGeometry.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RigidGeometry.log
