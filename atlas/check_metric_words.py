"""Classify five-site graphs by exact anonymous word probabilities."""
from itertools import combinations, permutations
from math import lcm
from collections import Counter, defaultdict
from check_metric_law import graph

n = 5
pairs = list(combinations(range(n),2))
unit = lcm(*range(1,n+3))
seen = set()
graphs = []
for mask in range(1<<len(pairs)):
    if mask in seen:
        continue
    links = [edge for k,edge in enumerate(pairs) if mask>>k&1]
    graphs.append(links)
    for p in permutations(range(n)):
        seen.add(sum(1<<pairs.index(tuple(sorted((p[i],p[j])))) for i,j in links))
assert len(graphs)==34 and len(seen)==1024


def signatures(links, limit):
    adj = graph(n,links)
    layer = {((0,)*(n+2),''):1}
    for t in range(1,limit+1):
        after = defaultdict(int)
        words = Counter()
        for (h,w),mass in layer.items():
            choices = [i for i,row in enumerate(adj) if all(h[i]<=h[j] for j in row)]
            weight = mass*(unit//len(choices))
            for i in choices:
                e = h[:i]+(h[i]+1,)+h[i+1:]
                z = w+('H' if i<n else 'AB'[i-n])
                after[e,z] += weight
                words[z] += weight
        assert sum(words.values()) == unit**t
        yield tuple(sorted(words.items()))
        layer = after


if __name__ == '__main__':
    for t, sigs in enumerate(zip(*(signatures(g,10) for g in graphs)),1):
        print(t,len(set(sigs)),flush=True)
        if len(set(sigs))==len(graphs):
            break
    assert t == 8
    # Independent subset recursion for ABHHHHHA. A final A requires every hidden
    # vertex to have fired once. A repeat before then makes this word impossible.
    from fractions import Fraction as Q
    from functools import cache

    def probability(links):
        adj = graph(n,links)
        @cache
        def finish(pending):
            if not pending:
                return Q(1,n+2)
            repeats = sum(i not in pending and pending.isdisjoint(adj[i]) for i in range(n))
            return sum(finish(pending-{i}) for i in pending)/(len(pending)+repeats)
        return finish(frozenset(range(n)))/((n+2)*(n+1))

    values = []
    for g,sig in zip(graphs,sigs):
        p = probability(g)
        assert p == Q(dict(sig)['ABHHHHHA'],unit**8)
        values.append(p)
    values.sort()
    assert len(set(values)) == 34
    assert all(probability([e for k,e in enumerate(pairs) if mask>>k&1]) in values
               for mask in range(1<<len(pairs)))
    print("ABHHHHHA:",len(values),min(values),max(values),
          "minimum gap",min(b-a for a,b in zip(values,values[1:])))
