#!/bin/sh
# From the project root. Requires only Lean Std and Python.
set -eu
out=.build/parity
mkdir -p "$out"
export LEAN_PATH="$out"
export PYTHONDONTWRITEBYTECODE=1
lean -j1 -DwarningAsError=true -R atlas -o "$out/ParityProof.olean" atlas/ParityProof.lean
lean -j1 -DwarningAsError=true -R atlas -o "$out/ParityQuery.olean" atlas/ParityQuery.lean
for name in tetrahedron magic-square large-1000 ring filled inconsistent; do
  case "$name" in
    ring|filled|inconsistent) exporter=parity_query ;;
    *) exporter=parity_export ;;
  esac
  case "$name" in
    ring|filled) result=answer ;;
    *) result=rejected ;;
  esac
  python3 "atlas/$exporter.py" "$name" > "$out/$name.lean"
  sed '/^open /a\
namespace DeepThought.Generated
' "$out/$name.lean" > "$out/Generated.lean"
  printf '\nend DeepThought.Generated\n#print axioms DeepThought.Generated.%s\n' "$result" >> "$out/Generated.lean"
  lean -j1 -DwarningAsError=true "$out/Generated.lean" > "$out/$name.log" || {
    head -c 700 "$out/$name.log"; exit 1;
  }
  python3 models/axioms.py "$out/Generated.lean" "$out/$name.log"
done
# Isolate each premise. Changing rows alone preserves the witness XOR.
# Dropping the final witness row preserves inclusion.
sed '/^def rows /s/(56, true)/(56, false)/' "$out/tetrahedron.lean" > "$out/absent.lean"
sed '/^def witness /s/, (56, true)//' "$out/tetrahedron.lean" > "$out/incomplete.lean"
# A duplicated model cannot prove openness. Reversing the conclusion cannot prove necessity.
sed -E 's/openBit rows 15 ([0-9]+) [0-9]+/openBit rows 15 \1 \1/' "$out/ring.lean" > "$out/duplicate.lean"
sed '/^theorem answer /s/15 true/15 false/g' "$out/filled.lean" > "$out/reversed.lean"
for name in absent incomplete duplicate reversed; do
  if lean -j1 -DwarningAsError=true "$out/$name.lean" > "$out/$name.log" 2>&1; then
    echo "Accepted forged witness $name"; exit 1
  fi
  grep -q '^is false' "$out/$name.log" || { head -c 500 "$out/$name.log"; exit 1; }
  echo "Rejected $name"
done
