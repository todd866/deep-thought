#!/bin/sh
set -eu
src=atlas/WeakLink.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WeakLink." $2 }' "$src"
} | cloud-lean > .build/WeakLink.log || { cat .build/WeakLink.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WeakLink.log
