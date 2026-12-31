#!/bin/sh
# Run from anywhere with a built Mathlib project as the only argument.
set -eu
if [ "$#" -ne 1 ]; then
  echo 'usage: sh atlas/check-hidden-product.sh /path/to/mathlib4' >&2
  exit 2
fi
project=$(CDPATH= cd -- "$1" && pwd)
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/HiddenProduct.lean
log=.build/HiddenProduct.log
{
  cat "$src"
  awk '/^theorem / {print "#print axioms DeepThought.HiddenProduct." $2}' "$src"
} | (cd "$project" && lake env lean -j2 --stdin) > "$log" || { cat "$log"; exit 1; }
python3 -B models/axioms.py "$src" "$log"
