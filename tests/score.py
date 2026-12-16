"""Fixture assertions and cross-tool comparison. Missing baseline runs stay missing."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import sys

empty = {'vacuous':4, 'flatOdd':4, 'nestedA':4, 'windowB':2, 'directA':2}
live = {'live','flatEven','nestedB','windowA','directB','family','bit'}
names = Path('targets.txt').read_text().splitlines()
assert {f'ParityPair.{n}' for n in set(empty) | live} == set(names)
hashes = {k: sha256(Path(p).read_bytes()).hexdigest() for k, p in
          [('bench_sha256','Bench.lean'), ('targets_sha256','targets.txt')]}
rows = [json.loads(line[3:]) for line in Path('.build/bench.log').read_text().splitlines()
        if line.startswith('DT ')]
assert [r['decl'] for r in rows] == names
for row in rows:
    key = row['decl'].split('.')[-1]
    if key in empty:
        assert row['status'] == 'empty' and row['minimal'], row
        assert set(row['deletions']) == set(row['laws']) and len(row['laws']) == empty[key]
        if key == 'nestedA':
            assert all('.inner.' in field for field in row['laws'])
    else:
        assert row['status'] == 'inhabited' and 'model' in row, row
        if key == 'windowA':
            assert row['model'] == {'1:x.n':4}
        if key == 'family':
            assert row['model']['1:b'] is True
report = {'metadata':dict(hashes, reader=sha256(Path('DeepThought.lean').read_bytes()).hexdigest()),
          'results':rows}
Path('.build/results.json').write_text(json.dumps(report, indent=2)+'\n')
print('Deep Thought', dict(Counter(r['status'] for r in rows)))
for tool in ['anchor', 'proofpatch']:
    path = Path('baselines') / f'{tool}-results.json'
    if not path.exists():
        if '--require-baselines' in sys.argv:
            raise FileNotFoundError(path)
        continue
    data = json.loads(path.read_text())
    assert all(data['metadata'][k] == v for k,v in hashes.items()), 'mismatched fixtures'
    if tool == 'proofpatch':
        assert data['metadata']['official_proofpatch_run'] is False
    assert [r['decl'] for r in data['results']] == names
    for row in data['results']:
        if row['status'] in {'empty', 'inhabited'}:
            assert (row['status'] == 'empty') == (row['decl'].split('.')[-1] in empty), row
    print('Anchor' if tool=='anchor' else 'Independent proxy',
          dict(Counter(r['status'] for r in data['results'])))
