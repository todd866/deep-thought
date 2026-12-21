"""Rigorous six-site matrix-element test from the eight-site stationary reduction."""
from fractions import Fraction as Q
from math import isqrt
from itertools import product

S = 10**12
WORDS = list(product((1, -1), repeat=8))
FLAG = [i for i,w in enumerate(WORDS) if w[3] == 1 and w[7] == -1]
I = WORDS.index((1,-1,-1,1,1,1,-1,-1))
J = WORDS.index((-1,1,1,1,-1,-1,1,-1))
PAIRS = [(i,j) for i,j in zip(FLAG, reversed(FLAG)) if i<j and i!=I]
assert I < J and (I ^ J) == 238 and len(PAIRS) == 31
assert all(i ^ j == 238 for i,j in PAIRS)


def weights(q):
    # T[k] = 2 cos(k theta) q^k at 2 cos(theta)=2-1/q.
    T = [2, 2*q-1]
    for _ in range(6):
        T.append((2*q-1)*T[-1]-q*q*T[-2])
    coef = [T[k]*q**(7-k) for k in range(8)]
    table = {}
    rate = 36*q**7
    for d in product((-1,0,1), repeat=8):
        dist = sum(a*a for a in d)*q**7
        for k in range(1,8):
            dist += coef[k]*sum(a*b for a,b in zip(d,d[k:]))
        assert dist >= 0
        table[d] = S*rate//(2*(rate+S*dist))
    return [[table[tuple((a-b)//2 for a,b in zip(x,y))] if x!=y else 0
             for y in WORDS] for x in WORDS]


def certify(q, *, phase=False):
    W = weights(q)
    diag = [S+36+sum(row) for row in W]
    U = [S]*256
    for _ in range(150):
        V = [(S*S-sum(w*z for w,z in zip(row,U)))//a for row,a in zip(W,diag)]
        if max(abs(v-u) for v,u in zip(V,U)) <= 2:
            break
        U = V
    assert 0 < min(U) and max(U) <= S
    residual = max(abs(a*u+sum(w*z for w,z in zip(row,U))-S*S)
                   for row,a,u in zip(W,diag,U))
    # Each floored weight errs by <1/S and multiplies a sum at most 2.
    # Strict row dominance >= 1 gives ||u-U/S||∞ <= err/S.
    err = (residual+510*S+S-1)//S
    assert err < 100000 and min(U)>err
    # All populations and target coherence in units of 1/(400*S^2).
    def diag_at(i, sign):
        return S*(S+199*(S-U[i]+sign*err))
    assert min(diag_at(i,-1) for i in FLAG)>0
    def trace(sign):
        return sum(diag_at(i,sign) for i in FLAG)
    def coherence(sign):
        return 199*(W[I][J]+int(sign>0))*(U[I]+U[J]+2*sign*err)
    def root_sum(sign):
        return sum(isqrt(diag_at(i,sign)*diag_at(j,sign))+int(sign>0) for i,j in PAIRS)
    def gap(sign):
        return coherence(sign)-root_sum(-sign)
    def fidelity(sign):
        return Q(diag_at(I,sign)+diag_at(J,sign)+2*coherence(sign),2*trace(-sign))
    bounds = [Q(gap(a),trace(b)) for a in (-1,1) for b in (-1,1)]
    if phase:
        # The quadratic twirl preserves this coherence and every diagonal.
        return (max(0,2*min(bounds)), max(0,2*max(bounds)),
                Q(1,2)+Q(coherence(-1),trace(1)), Q(1,2)+Q(coherence(1),trace(-1)))
    # Fixed linear correction from a single complementary pair.
    assert (105,135) in PAIRS
    def corrected(sign):
        return (fidelity(sign) + Q(diag_at(105,sign),4*trace(-sign))
                - Q(diag_at(135,-sign),2*trace(sign)))
    return fidelity(-1),fidelity(1),min(bounds),max(bounds),corrected(-1),corrected(1)


if __name__ == '__main__':
    for q in (5000,10000,20000,40000):
        print(q, *map(float,certify(q)))
