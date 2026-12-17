#!/bin/sh
# Run from the project root with Mathlib dependencies on LEAN_PATH.
set -eu
out=.build/ontology
mkdir -p "$out"
export LEAN_PATH="$out:${LEAN_PATH:?Set LEAN_PATH to a compatible Mathlib build}"
for name in ClockPair MetaLoop ShearRecord Ontology Pointer; do
  lean -j1 -DwarningAsError=true -R atlas -o "$out/$name.olean" "atlas/$name.lean"
done
