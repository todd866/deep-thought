"""Read-only census of trusted Lean 4.36 project snapshots. Never calls lake update."""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".build"
LIB = Path(".lake/build/lib/lean")


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def parse_log(log, modules):
    """Lean may materialise the same generated equation lemma in several modules."""
    unique, first, repeats, seen = {}, {}, {}, []
    for line in log.splitlines():
        if line.startswith('MODULE '):
            seen.append(line[7:])
        elif line.startswith('DT '):
            row = json.loads(line[3:])
            decl = row['decl']
            if decl in unique:
                if row != unique[decl]:
                    raise ValueError(f'disagreement between occurrences of {decl}')
                repeats.setdefault(decl, []).append(seen[-1])
            else:
                unique[decl], first[decl] = row, seen[-1]
    if seen != modules:
        raise ValueError('incomplete or out-of-order module import')
    return [dict(row, module=first[n]) for n, row in unique.items()], repeats


def run(root, name, output, only):
    if not re.fullmatch(r'[a-zA-Z0-9_-]+', name):
        raise ValueError(name)
    if (root / 'lean-toolchain').read_text().strip() != (ROOT / 'lean-toolchain').read_text().strip():
        raise ValueError("this reader requires the pinned toolchain")
    head = subprocess.check_output(['git','-C',root,'rev-parse','HEAD'], text=True).strip()
    paths = [BUILD]
    if (root / '.lake/packages/whole/lean/mathlib' / LIB).is_dir() and not (root/'Unification').exists():
        paths.append(root / '.lake/packages/whole/lean/mathlib' / LIB)
    shadows = paths.copy()
    paths.append(root / LIB)
    paths.extend(sorted(root.glob('.lake/packages/*/.lake/build/lib/lean')))
    modules, missing, stale, skipped = {}, [], [], []
    sources = []
    for base, dirs, files in os.walk(root):
        dirs[:] = [d for d in dirs if not d.startswith('.')]
        sources.extend(Path(base) / f for f in files if f.endswith('.lean'))
    for src in sorted(sources):
        rel = src.relative_to(root)
        if rel.name == 'lakefile.lean' or any(p.startswith('.') for p in rel.parts):
            continue
        mod = '.'.join(rel.with_suffix('').parts)
        if only and not any(mod == r or mod.startswith(r+'.') for r in only):
            continue
        if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*', mod):
            skipped.append(mod)
            continue
        obj = root / LIB / rel.with_suffix('.olean')
        if not obj.is_file():
            missing.append(mod)
            continue
        if obj.stat().st_mtime_ns < src.stat().st_mtime_ns:
            stale.append(mod)
        if any((d / rel.with_suffix('.olean')).exists() for d in shadows):
            raise ValueError(f"dependency shadows target {mod}")
        modules[mod] = digest(obj)
    if not modules:
        raise ValueError("No source-matched compiled modules")
    driver = BUILD / f"Read_{name}.lean"
    driver.write_text('import DeepThought\n' + ''.join(f'import {m}\n' for m in modules)
                      + 'set_option maxHeartbeats 0\nrun_meta DeepThought.scan #['
                      + ',\n'.join(f'`{m}' for m in modules) + ']\n')
    print(f'{name}: loading {len(modules)} modules, {len(stale)} directly stale', flush=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in paths if p.is_dir()))
    proc = subprocess.run(['lean','-j1',driver], cwd=ROOT, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1200)
    (BUILD / f'{name}.log').write_text(proc.stdout)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-1300:] + f" (see .build/{name}.log)")
    rows, repeats = parse_log(proc.stdout, list(modules))
    for mod, sha in modules.items():
        if digest((root / LIB / Path(*mod.split('.'))).with_suffix('.olean')) != sha:
            raise ValueError(f'{mod} changed during scan')
    counts = dict(Counter(r['status'] for r in rows))
    output.mkdir(exist_ok=True, parents=True)
    data = dict(name=name, checkout_head=head, reader=digest(ROOT/'DeepThought.lean'),
                modules=modules, source_newer=stale, missing=missing, skipped=skipped,
                counts=counts, repeated_in=repeats, results=rows)
    (output / f'{name}.json').write_text(json.dumps(data, ensure_ascii=False, separators=(',',':'))+'\n')
    print(name, counts, 'missing',len(missing),'skipped',len(skipped), flush=True)
    for row in rows:
        if row['status']=='empty':
            print(row, flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('name')
    p.add_argument('project',type=Path)
    p.add_argument('--only', nargs='+', help='optional module roots')
    p.add_argument('--output', type=Path, default=ROOT / 'private')
    a = p.parse_args()
    BUILD.mkdir(exist_ok=True)
    subprocess.run(['lean','-o',BUILD/'DeepThought.olean','DeepThought.lean'],cwd=ROOT,check=True)
    run(a.project.resolve(),a.name,a.output,a.only)
