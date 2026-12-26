#!/bin/sh
set -eu
src=atlas/FaultAudit.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultAudit." $2 }' "$src"
} | cloud-lean > .build/FaultAudit.log || { head -45 .build/FaultAudit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultAudit.log
