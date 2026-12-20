#!/bin/sh
set -eu
src=atlas/PhaseSlack.lean
mkdir -p .build
{
  cat atlas/PhaseSwitch.lean; sed "/^import /d" atlas/PhaseRing.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseSlack." $2 }' "$src"
} | cloud-lean > .build/PhaseSlack.log || { cat .build/PhaseSlack.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseSlack.log
