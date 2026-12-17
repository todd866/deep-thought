#!/bin/sh
# Run from the repository root under the normal build slot.
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 -DwarningAsError=true -R models -o "$out/SquareParityKernel.olean" models/SquareParityKernel.lean
python3 -m models.square_parity_kernel > "$out/ParityRun.lean"
lean -j1 -DwarningAsError=true -R "$out" -o "$out/ParityRun.olean" "$out/ParityRun.lean" > "$out/audit" || { cat "$out/audit"; exit 1; }
python3 - "$out/audit" <<'PY'
from pathlib import Path
import sys
lines = Path(sys.argv[1]).read_text().splitlines()
expected = {f"'DeepThought.SquareParityKernel.order{r}{side}' does not depend on any axioms"
            for r in range(1,65) for side in ("Base","Tail")}
if set(lines)!=expected or len(lines)!=128:
    raise SystemExit(f"unexpected audit output, missing {expected-set(lines)}")
print("128 parity certificates checked without axioms")
PY

if [ "${1:-}" = --intervals ]; then
  # Keep the integer-only replay independent of Mathlib. For the full
  # proof, use built package dependencies and rebuild every local module.
  packages=${PARITY_PACKAGES:-../lean-law/.lake/packages}
  for lib in "$packages"/*/.lake/build/lib/lean; do
    if [ -d "$lib" ]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
  done
  for name in Decision Xor Lift Moments Sound Array Mix; do
    lean -j1 -DwarningAsError=true -R models -o "$out/SquareParity$name.olean" "models/SquareParity$name.lean"
  done
  python3 -m models.square_parity_intervals > "$out/ParityIntervals.lean"
  lean -j1 -DwarningAsError=true -R "$out" "$out/ParityIntervals.lean" > "$out/intervals" || {
    head -30 "$out/intervals"
    exit 1
  }
  python3 - "$out/intervals" <<'PY'
from pathlib import Path
import sys
lines = Path(sys.argv[1]).read_text().splitlines()
expected = {f"'DeepThought.SquareParityMix.interval{r}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for r in range(1,65)}
if len(lines)!=64 or set(lines)!=expected:
    raise SystemExit(f"unexpected interval audit, missing {expected-set(lines)}")
print("64 sharp decoder intervals checked with standard Lean axioms")
PY
fi
