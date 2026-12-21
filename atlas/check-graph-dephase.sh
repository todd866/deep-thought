#!/bin/sh
set -eu
src=atlas/GraphDephase.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GraphDephase." $2 }' "$src"
} | cloud-lean > .build/GraphDephase.log || { cat .build/GraphDephase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GraphDephase.log
