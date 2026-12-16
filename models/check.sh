#!/bin/sh
# Run from the repository root, with a built mathlib in LEAN_PATH.
set -eu
cd "$(dirname "$0")/.."
export LC_ALL=C
out=${MODEL_OUTPUT:-.build/models/current}
mkdir -p "$out" .build/models
export LEAN_PATH="$out:.build:${LEAN_PATH:-}"
lean -j1 -DwarningAsError=true -o .build/RegistrationHorizon.olean RegistrationHorizon.lean
# Compile local imports before their consumers even on the first build.
python3 -B - > "$out/modules.list" <<'PYTHON'
from graphlib import TopologicalSorter
from pathlib import Path
import re

files = {f.stem: f for f in sorted(Path("models").glob("*.lean"))}
dependencies = {
    name: [d for d in re.findall(r"^import\s+(\w+)\s*$", src.read_text(), re.M) if d in files]
    for name, src in files.items()
}
for name in TopologicalSorter(dependencies).static_order():
    print(files[name])
PYTHON
while IFS= read -r src; do
  name=$(basename "$src" .lean)
  checks="$out/$name.lean"
  cat "$src" > "$checks"
  printf '\n' >> "$checks"
  awk -v ns="$name" '/^theorem / {print "#print axioms DeepThought." ns "." $2}' "$src" >> "$checks"
  lean -j1 -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$checks" > ".build/models/$name.log" ||
    { cat ".build/models/$name.log"; exit 1; }
  python3 -B models/axioms.py "$src" ".build/models/$name.log"
done < "$out/modules.list"
sh models/check-mark-examples.sh
