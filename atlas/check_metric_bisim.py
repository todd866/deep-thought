"""Build by local increments, verify independently by enumerating all legal cuts."""
from itertools import combinations, product
from pathlib import Path
import json
import sys

OUT = Path(__file__).with_name('metric_bisim.json')
LABELS = 'HHHHHHAB'


def construct():
    rows = {}
    for network in ('bipartite','prism'):
        def linked(i,j):
            if max(i,j) >= 6:
                return min(i,j) < 6
            if network == 'bipartite':
                return i//3 != j//3
            return i != j and (i//3 == j//3 or i%3 == j%3)

        todo = [(0,)*8]
        seen = set(todo)
        for h in todo:
            edges = []
            for i in range(8):
                if any(linked(i,j) and h[j]<h[i] for j in range(8)):
                    continue
                v = tuple(z+(j==i) for j,z in enumerate(h))
                v = tuple(z-min(v) for z in v)
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
                edges.append((LABELS[i],(network,v)))
            rows[network,h] = edges
    classes = dict.fromkeys(rows,0)
    while True:
        index, updated = {}, {}
        for key,row in rows.items():
            sig = tuple(sorted((label,classes[target]) for label,target in row))
            updated[key] = index.setdefault(sig,len(index))
        if updated == classes:
            break
        classes = updated
    return {name:{''.join(map(str,h)):c for (g,h),c in classes.items() if g==name}
            for name in ('bipartite','prism')}


def verify(cert):
    hidden = {
        'prism':[(0,1),(1,2),(0,2),(3,4),(4,5),(3,5),(0,3),(1,4),(2,5)],
        'bipartite':list(product(range(3),range(3,6))),
    }
    common = {}
    for name,links in hidden.items():
        triangles = sum(all(e in links for e in combinations(triple,2))
                        for triple in combinations(range(6),3))
        assert triangles == (2 if name=='prism' else 0)
        edges = links+list(product(range(6),(6,7)))

        def legal(h):
            return all(abs(h[i]-h[j])<=1 for i,j in edges)

        def tag(h):
            return ''.join(str(z-min(h)) for z in h)

        codes = cert[name]
        cuts = [h for h in product(range(3),repeat=8) if min(h)==0 and legal(h)]
        assert {tag(h) for h in cuts} == set(codes) and len(cuts)==281
        assert set(codes.values())==set(range(44))
        moves = 0
        for h in cuts:
            row = []
            for i in range(8):
                v = list(h)
                v[i] += 1
                if legal(v):
                    row.append(('H' if i<6 else 'AB'[i-6],codes[tag(v)]))
            assert row
            moves += len(row)
            row.sort()
            assert common.setdefault(codes[tag(h)],row) == row
        print(name,len(cuts),'states',moves,'moves',triangles,'hidden triangles')
    assert cert['prism']['00000000']==cert['bipartite']['00000000']
    print(len(common),'common classes, all labelled transition multisets match')


if __name__ == '__main__':
    fresh = construct()
    verify(fresh)
    if '--write' in sys.argv:
        OUT.write_text(json.dumps(fresh,sort_keys=True,indent=2)+'\n')
    assert json.loads(OUT.read_text()) == fresh
