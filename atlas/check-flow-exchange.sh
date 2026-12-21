#!/bin/sh
set -eu
src=atlas/FlowExchange.lean
mkdir -p .build
{
  cat atlas/FlowContrast.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FlowExchange." $2 }' "$src"
} | cloud-lean > .build/FlowExchange.log || { cat .build/FlowExchange.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FlowExchange.log
