"""Uniform complete cue graphs. Classify rounded leaf signs on K4."""
from fractions import Fraction as F
from itertools import combinations
from math import cos,pi,sqrt

PAIRS = tuple(combinations(range(4),2))


def sensitivity_squared(n):
    if type(n) is not int or n<3:
        raise ValueError("at least three vertices")
    return F(n*(2*n-3),4*(n-2))


def h(z):
    return (1+sqrt((1+z)/2))/2


def upper(n):
    """Second-moment upper bound on win probability."""
    sensitivity_squared(n)
    return .5+sqrt(2)/4*h(sqrt(n/(2*(n-1))))


def polygon(n):
    """Attained win probability. Exact for three through six vertices."""
    sensitivity_squared(n)
    return .5+sqrt(2)/4*sum((1+cos(abs(pi*j/n-pi/2)/2))/2
                              for j in range(1,n))/(n-1)


def classify(signs):
    """Return an obstruction or the switched tournament and vertex order."""
    def tau(i,j):
        return -signs[i,j]*signs[j,i]
    for i,j,k in combinations(range(4),3):
        if tau(i,j)*tau(j,k)*tau(k,i)<0:
            return "conflict",(i,j,k),None
    flip = [1]+[tau(0,j) for j in range(1,4)]
    skew = {(i,j):flip[i]*s for (i,j),s in signs.items()}
    switch = [1]+[skew[0,j] for j in range(1,4)]
    s = {(i,j):switch[i]*switch[j]*v for (i,j),v in skew.items()}
    degree = {i:sum(s[i,j]>0 for j in range(1,4) if i!=j) for i in range(1,4)}
    if len(set(degree.values()))==1:
        return "cyclic",(0,1,2,3),s
    return "ordered",(0,*sorted(degree,key=degree.get,reverse=True)),s
