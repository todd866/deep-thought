#!/bin/sh
set -eu
mkdir -p .build
{
  cat atlas/LineBases.lean
  sed '/^import /d' atlas/WalshEight.lean atlas/GridFrame.lean
  for m in LineBases WalshEight GridFrame; do
    awk -v mod="$m" '/^theorem / { print "#print axioms DeepThought." mod "." $2 }' "atlas/$m.lean"
  done
} | cloud-lean > .build/GridBundle.log || { head -65 .build/GridBundle.log; exit 1; }
for m in LineBases WalshEight GridFrame; do
  grep "'DeepThought.$m\." .build/GridBundle.log > ".build/$m.log"
  python3 -B models/axioms.py "atlas/$m.lean" ".build/$m.log"
done
