"""Direct exact forward enumeration. No quotient or missing-pair formula."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import lcm

UNIT = lcm(*range(1,9))


def laws(prism):
    links = ([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]
             if prism else list(product(range(3),range(3,6))))
    links += list(product(range(6),(6,7)))

    @cache
    def choices(h):
        edges = []
        for i in range(8):
            v = h[:i]+(h[i]+1,)+h[i+1:]
            if all(abs(v[a]-v[b])<=1 for a,b in links):
                edges.append((i,v))
        return edges

    records = [Counter() for _ in range(9)]
    marked = [Counter() for _ in range(9)]
    returned = Counter()

    def walk(h, order, word, flag, mass):
        t = len(word)
        records[t][word] += mass
        marked[t][flag] += mass
        if t == 8:
            if word[0] == word[-1]:
                returned['all'] += mass
            if flag[0] == flag[-1] == '1':
                returned['marked'] += mass
            return
        row = choices(h)
        for i,v in row:
            new = order if i>=6 or i in order else order+(i,)
            letter = ('A' if i==6 else 'B') if i>=6 else str(new.index(i))
            walk(v,new,word+letter,flag+str(int(i==0)),mass*(UNIT//len(row)))

    walk((0,)*8,(),'','',1)
    for t in range(9):
        assert sum(records[t].values()) == sum(marked[t].values()) == UNIT**t
    return records,marked,{k:Q(v,UNIT**8) for k,v in returned.items()}


if __name__ == '__main__':
    a,m,p = laws(False)
    b,n,q = laws(True)
    assert a[:8]==b[:8] and a[8]!=b[8]
    assert m[:8]==n[:8] and m[8]!=n[8]
    assert p == {'all':Q(43,504),'marked':Q(17,1512)}
    assert q == {'all':Q(41,504),'marked':Q(16,1512)}
    for rows,expected in ((a,Q(17,252)),(b,Q(16,252))):
        hidden = sum(v for w,v in rows[8].items() if w[0].isdigit() and w[0]==w[-1])
        assert Q(hidden,UNIT**8)==expected
    print("Anonymous identities A,B plus hidden first-appearance ranks:",[len(z) for z in a])
    print("K3,3",p,"prism",q)
