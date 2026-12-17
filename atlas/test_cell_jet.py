"""Exact Fourier derivatives of periodic mean stretching. No mode truncation."""
from fractions import Fraction as Q
from math import comb
import unittest


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def combine(*terms):
    out = {}
    for scale, field in terms:
        for key, v in field.items():
            w = out.setdefault(key, [0, 0, 0])
            for i in range(3):
                w[i] += scale*v[i]
    return {k: v for k, v in out.items() if any(v)}


def initial(e):
    # Key (wave vector, imaginary flag). Each term is i^flag times a real vector.
    out = {}
    for j in range(3):
        for s in (-1, 1):
            k = tuple(s*int(i == j) for i in range(3))
            re, im = [0]*3, [0]*3
            re[(j-1)%3] = Q(1, 2)
            im[(j+1)%3] = Q(-s*(1+e if j == 2 else 1), 2)
            out[k, 0], out[k, 1] = re, im
    return out


def euler(u, v):
    # Fourier convolution of -P[(u · grad)v] with the Leray projection P.
    out = {}
    for (p, a), x in u.items():
        for (q, b), y in v.items():
            m = a+b+1
            factor = (-1 if m < 2 else 1)*dot(x, q)
            if not factor:
                continue
            k = tuple(i+j for i, j in zip(p, q))
            assert any(k)
            z = out.setdefault((k, m%2), [0, 0, 0])
            for i in range(3):
                z[i] += factor*y[i]
    for (k, _), z in out.items():
        parallel = Q(dot(k, z), dot(k, k))
        for i in range(3):
            z[i] -= parallel*k[i]
    return combine((1, out))


def lap(u):
    return {(k, a): [-dot(k, k)*x for x in v] for (k, a), v in u.items()}


def production(u, b):
    # Mean <(-Δ-I)u, B(u,u)> by Parseval and energy conservation.
    return sum((dot(k, k)-1)*dot(v, b[k, a])
               for (k, a), v in u.items() if (k, a) in b)


def derivatives(e, nu, order):
    u, b, result = [initial(e)], [], []
    for n in range(order+1):
        b.append(combine(*((comb(n, i), euler(u[i], u[n-i])) for i in range(n+1))))
        result.append(sum(comb(n, i)*production(u[i], b[n-i]) for i in range(n+1)))
        u.append(combine((nu, lap(u[n])), (1, b[n])))
    return result


class CellJet(unittest.TestCase):
    def test_through_third_order(self):
        # A velocity derivative of order n has degrees at most (n+1,n)
        # in (e,nu). The cubic observable therefore has degrees (n+3,n).
        for e in range(-3, 4):
            for nu in range(4):
                with self.subTest(e=e, nu=nu):
                    self.assertEqual(derivatives(e, nu, 3),
                                     [0, Q(e*e, 2), -4*nu*e*e,
                                      Q((72*nu*nu-1)*e*e, 3)])
