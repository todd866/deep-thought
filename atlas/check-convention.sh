#!/bin/sh
set -eu
src=atlas/Convention.lean
mkdir -p .build
{
  cat atlas/Turnover.lean
  sed '/^import Turnover$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Convention." $2 }' "$src"
} | cloud-lean > .build/Convention.log || { cat .build/Convention.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Convention.log
