#!/bin/sh
# Run from anywhere with a built Mathlib project as the only argument.
set -eu
if [ "$#" -ne 1 ]; then
  echo 'usage: sh atlas/check-viscous-forecast.sh /path/to/mathlib4' >&2
  exit 2
fi
project=$(CDPATH= cd -- "$1" && pwd)
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ViscousForecast.lean
log=.build/ViscousForecast.log
{
  cat "$src"
  awk '/^theorem / {print "#print axioms DeepThought.ViscousForecast." $2}' "$src"
} | (cd "$project" && lake env lean -j2 --stdin) > "$log" || { cat "$log"; exit 1; }
python3 -B models/axioms.py "$src" "$log"
