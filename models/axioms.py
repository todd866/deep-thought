"""Fail closed if any named public theorem was missed or used an unexpected axiom."""
from pathlib import Path
import re
import sys

src, log = map(Path, sys.argv[1:3])
namespace = sys.argv[3] if len(sys.argv) > 3 else "DeepThought"
names = re.findall(r'^theorem (\S+)', src.read_text(), re.M)
expected = {namespace + "." + src.stem + '.' + n for n in names}
found = {}
for name, deps in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                             log.read_text()):
    found[name] = {s.strip() for s in deps.split(',') if s.strip()}
if not names or set(found) != expected:
    raise SystemExit(f'Incomplete axiom audit for {src}: {set(found) ^ expected}')
for name, deps in found.items():
    extra = deps - {'propext', 'Quot.sound', 'Classical.choice'}
    if extra:
        raise SystemExit(f'{name} uses {extra}')
print(f'{src}: {len(found)} public theorems checked')
