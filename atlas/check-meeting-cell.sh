#!/bin/sh
set -eu
src=atlas/MeetingCell.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MeetingCell." $2 }' "$src"
} | cloud-lean > .build/MeetingCell.log || { head -45 .build/MeetingCell.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MeetingCell.log
