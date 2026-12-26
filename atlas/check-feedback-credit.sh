#!/bin/sh
set -eu
src=atlas/FeedbackCredit.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FeedbackCredit." $2 }' "$src"
} | cloud-lean > .build/FeedbackCredit.log || { head -45 .build/FeedbackCredit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FeedbackCredit.log
