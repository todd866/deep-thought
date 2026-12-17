"""Simultaneous two-reply magic square with two transverse directions."""
from collections import Counter
from itertools import product
from math import cos, pi, sin, sqrt


def cycle(menu):
    # Each line selects no variable cells or omits exactly one.
    left, right = menu[:3], menu[3:]
    edges = [(i,3+j) for i,j in product(range(3),repeat=2)
             if left[i] not in (-1,j) and right[j] not in (-1,i)]
    while edges:
        degree = Counter(v for e in edges for v in e)
        kept = [e for e in edges if min(degree[v] for v in e)>1]
        if kept == edges:
            break
        edges = kept
    return len(edges)


def menu_counts():
    return Counter(map(cycle, product(range(-1,3),repeat=6)))


def best(c):
    if not 0 <= c <= 1:
        raise ValueError("expected nonnegative phase moment at most one")
    return max(((8/9, 0), ((7+sqrt(2)*c)/9, 4),
                ((12+3*sqrt(3)*c)/18, 6)))


def observed(theta, phi, c):
    """Direct Pauli action on |word,word> and its bitwise complement."""
    total = 0j
    for w in product((1,-1), repeat=4):
        y = [1j*sign for sign in w]
        alice = (cos(theta)*y[0]+sin(theta))*y[1]*y[2]*y[3]
        bob = cos(phi)+sin(phi)*y[0]
        total += c*y[0]*y[1]*y[2]*y[3]*alice*bob
    return (total/16).real


def cycle_score(n,c):
    if n not in (4,6):
        raise ValueError("choose 4 or 6")
    edges = []
    for i in range(n):
        a,b = i,(i+1)%n
        if a%2:
            a,b = b,a
        edges.append((-1 if i==n-1 else 1)*observed(a*pi/n,b*pi/n,c))
    return (18-n+sum(edges))/18


if __name__ == '__main__':
    print(menu_counts())
    print(1/sqrt(2),2/(3*sqrt(3)-2*sqrt(2)))
    for c in (0.7,0.8,1):
        print(c,best(c))
