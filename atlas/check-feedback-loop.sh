#!/bin/sh
set -eu
src=atlas/FeedbackLoop.lean
mkdir -p .build
{
  cat atlas/RecordFeedback.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FeedbackLoop." $2 }' "$src"
} | cloud-lean > .build/FeedbackLoop.log || { tail -60 .build/FeedbackLoop.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FeedbackLoop.log
