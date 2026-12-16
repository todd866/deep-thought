"""A three-round private binary game with a path of vulnerable inputs."""
from collections import Counter
from fractions import Fraction as F
from itertools import product

KEYS = tuple(product(range(2),repeat=2))
COIN = ((0,F(1,2)),(1,F(1,2)))


def sure(b):
    return ((b,F(1)),)


def first(i,key):
    u,v = key
    if i == 0:
        return sure(u)
    return sure(1-u) if i == 1+v else COIN


def second(i,j,key,a,split=False):
    u,v = key
    if split:
        leaf = a^u
        pair = (0,2) if leaf else (0,1)
        if j in pair:
            return sure(pair.index(j)^v)
        return sure(v^leaf^1) if i == 2-v else COIN
    if j != 2:
        return sure(j^v)
    return sure(a^u) if i == 2-v else COIN


def prefix(i,j,key,split=False):
    return {(a,b):p*q for a,p in first(i,key) for b,q in second(i,j,key,a,split)}


def color(key,a,b,split=False):
    u,v = key
    if u == a:
        return v
    if split:
        return ((2,0),(1,2))[b][v]
    return 1-v if b else 2


def targets(key,a,b,c,split=False):
    """Bob puts the negative sign in column two at the indicated row."""
    u,v = key
    scale = 2 if split and u!=a else 1
    return (1+v if u==a else 0, scale*(1-(b^v)), (color(key,a,b,split)+c)%3)


def last(i,j,r,key,a,b,split=False):
    # Alice knows the prefix and its possible keys. No column is used.
    possible = [k for k in KEYS if (a,b) in prefix(i,j,k,split)]
    if len(possible)==1:
        return COIN
    if len(possible)!=2 or key not in possible:
        raise ValueError("unexpected support")
    x,y = possible
    for c in (0,1):
        if targets(x,a,b,c,split)[2]!=r and targets(y,a,b,1-c,split)[2]!=r:
            return sure(c if key==x else 1-c)
    raise ValueError("no complementary encoding")


def law(rows,split=False):
    i,j,r = rows
    for key in KEYS:
        for (a,b),p in prefix(i,j,key,split).items():
            for c,q in last(i,j,r,key,a,b,split):
                yield key,(a,b,c),targets(key,a,b,c,split),p*q/4


def answers(row,col,target):
    alice = (1,1,0) if row==0 else (0,0,0)
    bob = tuple(int(t==(target if col==2 else 0)) for t in range(3))
    return alice,bob


def audit(split=False):
    """Average final loss conditional on earlier rows and messages."""
    risk = Counter()
    for rows in product(range(3),repeat=3):
        messages = Counter()
        for _,word,ts,p in law(rows,split):
            messages[word] += p
            for t,(i,target) in enumerate(zip(rows,ts,strict=True)):
                for j in range(3):
                    a,b = answers(i,j,target)
                    if sum(a)%2 or sum(b)%2!=1:
                        raise AssertionError("illegal answer")
                    if a[j]!=b[i]:
                        if t!=2:
                            raise AssertionError("early loss")
                        risk[word[:2],rows[:2]] += p*4/9
        if len(messages)!=8 or set(messages.values())!={F(1,8)}:
            raise AssertionError((rows,messages))
    return risk


def edges(vertices):
    return {(x,y) for x in vertices for y in vertices if x<y and
            sum(i!=j for i,j in zip(x,y,strict=True))==1}
