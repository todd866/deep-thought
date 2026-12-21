"""Check the signed-law reduction before applying the Lean decision bounds."""
from itertools import permutations, product
from collections import Counter
from fractions import Fraction as Q
from math import factorial
from check_metric_return import laws, UNIT

a,b = (laws(g)[0][8] for g in (False,True))
gap = {w:Q(a[w]-b[w],UNIT**8) for w in a.keys() | b.keys()}
assert sum(gap.values())==0
tv = sum(v for v in gap.values() if v>0)
assert tv==Q(1,42)
for t in (a,b):
    print("Adjacent repeat",Q(sum(v for w,v in t.items() if w[6]==w[7]),UNIT**8))
assert sum(v for w,v in gap.items() if w[7]==w[6]) == -tv
for i in range(7):
    for j in range(i+1,8):
        assert sum(v for w,v in gap.items() if w[i]==w[j]) == (Q(1,252) if j==7 and i<6 else -tv if i==6 else 0)

# Assign hidden names uniformly without replacement, independently each run.
# Each of the 150 nonzero nickname patterns has exactly five distinct hidden sites.
# The same number (720) of label assignments applies to each of these patterns.
diff = Counter()
for word,value in gap.items():
    if not value:
        continue
    assert set(word[:-1])==set("01234AB") and word[6]=='4'
    for names in permutations('012345'):
        named = ''.join(names[int(z)] if z.isdigit() else z for z in word)
        diff[named] += int(value*5040)
assert len(diff)==150*factorial(6)
prefixes = {w[:7] for w in diff}
rows = Counter()
for prefix in prefixes:
    j = int(prefix[6])
    k, = set(range(6))-{int(z) for z in prefix if z.isdigit()}
    assert diff[prefix+'A']==diff[prefix+'B']==0
    vector = tuple(diff[prefix+str(i)] for i in range(6))
    assert vector==tuple(-4 if i==j else 0 if i==k else 1 for i in range(6))
    rows[j,k,vector]+=1
assert len(rows)==30 and set(rows.values())=={720}
print(len(prefixes),"informative labelled prefixes. Every transfer verified.")

# For each pair of outputs the encoder may choose its bit after the whole prefix.
# These 64 maps exhaust outputs on hidden names. Visible endings have zero gap.
rules = list(product((0,1),repeat=6))
def inner(answer,row):
    return sum(a*x for a,x in zip(answer,row))
scores = [[inner(answer,row) for _,_,row in rows] for answer in rules]
best = max(sum(map(max,u,v)) for u,v in product(scores,repeat=2))
balanced = sum(inner(tuple(int((i<3)!=(j<3)) for i in range(6)),row) for j,k,row in rows)
assert best == balanced == 72
assert Q(best,5040)==Q(1,70)==tv*Q(3,5)
print("4096 binary rules. Full gap",tv,"one-bit carry gap",Q(best,5040))

# A zero-loss code must score four on each of these six distinct prefix types.
cycle = [v for j,k,v in rows if k==(j+1)%6]
assert len(cycle)==6
assert max(sum(inner(rule,row)==4 for row in cycle) for rule in rules)==1
assert all(inner(tuple(int(i!=j) for i in range(6)),row)==4 for j,k,row in rows)
print("Six response states necessary and sufficient for zero loss in separation.")
