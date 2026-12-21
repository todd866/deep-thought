#!/bin/sh
set -eu
src=atlas/RecordFeedback.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordFeedback." $2 }' "$src"
} | cloud-lean > .build/RecordFeedback.log || { tail -60 .build/RecordFeedback.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordFeedback.log
