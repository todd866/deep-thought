"""Exact small Clifford shift devices. Common scalar factors are left in the gates."""
from math import sqrt

from models.square_idle import optimal, weights


def mul(a,b):
    cols = tuple(zip(*b))
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in cols) for row in a)


def adj(a):
    return tuple(tuple(x.conjugate() for x in row) for row in zip(*a))


def combine(a,b,k=1):
    return tuple(tuple(x+k*y for x,y in zip(r,s)) for r,s in zip(a,b))


def scale(a,k):
    return tuple(tuple(k*x for x in row) for row in a)


def kron(a,b):
    return tuple(tuple(x*y for x in r for y in s) for r in a for s in b)


def gates(qubits):
    """Return I, anticommuting axes, and two gates scaled by sqrt(2^(2q-1))."""
    if qubits < 1:
        raise ValueError("positive number of qubits required")
    i2 = ((1,0),(0,1))
    x,y,z = ((0,1),(1,0)), ((0,-1j),(1j,0)), ((1,0),(0,-1))
    axes = []
    for j in range(qubits):
        for a in (x,y):
            g = ((1,),)
            for factor in [z]*j+[a]+[i2]*(qubits-j-1):
                g = kron(g,factor)
            axes.append(g)
    identity = mul(axes[0],axes[0])
    omega = identity
    for g in axes:
        omega = mul(omega,g)
    plus = identity
    for a,b in zip(axes,axes[1:]):
        plus = mul(plus,mul(omega,combine(a,b,-1)))
    minus = mul(mul(omega,axes[0]),plus)
    return identity,axes,plus,minus


def quantum(n):
    return (1+sqrt(sum(w*w for w in weights(n))))/2


if __name__ == "__main__":
    for n in (1,2,4,8,12):
        print(n, float(optimal(n)), quantum(n), (n+2)//2)
