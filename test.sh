#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
export LEAN_PATH=.build
for file in Worlds Conventions Tower Selection RegistrationHorizon Calibration Suspension DeepThought Bench; do
  lean -j1 -DwarningAsError=true -o ".build/$file.olean" "$file.lean"
done
lean -j1 -DwarningAsError=true atlas/Clockless.lean
lean -j1 -DwarningAsError=true tests/Guard.lean
lean -j1 -DwarningAsError=true tests/Selection.lean
lean -j1 -DwarningAsError=true tests/Calibration.lean
{
  echo 'import DeepThought
import Bench
set_option maxHeartbeats 0
run_meta do'
  while read -r name; do printf '  DeepThought.audit `%s\n' "$name"; done < targets.txt
} > .build/Check.lean
lean -j1 .build/Check.lean > .build/bench.log || { cat .build/bench.log; exit 1; }
python3 -B tests/score.py "$@"
python3 -B -m unittest discover -s atlas -v
python3 -B -m unittest discover -s models -v
python3 -B -m unittest discover -s tests -v
python3 -B atlas/emit.py > .build/Atlas.lean
lean -j1 -DwarningAsError=true .build/Atlas.lean
