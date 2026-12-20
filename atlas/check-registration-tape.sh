#!/bin/sh
set -eu
src=atlas/RegistrationTape.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RegistrationTape." $2 }' "$src"
} | cloud-lean > .build/RegistrationTape.log || { cat .build/RegistrationTape.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RegistrationTape.log
