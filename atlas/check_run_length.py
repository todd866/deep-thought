"""Outward integer intervals for every ten-symbol comparison, with pulse error."""
from itertools import product

S = 10**12
D = 24*S*S
def raw(x):
    return x*(27*S*S-x*x)

def clip(x):
    return min(3*S,max(-3*S,x))

def advance(lo,hi,match):
    assert -3*S <= lo <= hi <= 3*S
    # f is increasing here, its derivative is (9-x²)/8.
    mid = (-277 if match else 6000)*S//1000
    err = 12*S//1000
    return clip(raw(lo)//D+mid-err),clip(-((-raw(hi))//D)+mid+err)

assert advance(-3*S,3*S,False)==(3*S,3*S)
margin = 3*S
for pattern in product((False,True),repeat=10):
    lo = hi = 3*S
    for i,matched in enumerate(pattern,1):
        lo,hi = advance(lo,hi,matched)
        if i==10 and all(pattern):
            assert hi<0
            margin=min(margin,-hi)
        else:
            assert lo>0
            margin=min(margin,lo)
print('1024 patterns, certified absolute sign margin >=',margin,'/',S)
