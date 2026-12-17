"""Exact periodic Fourier checks of identities used in the whole-space estimate."""
from itertools import product
import unittest


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def field(odd, weights):
    # Coefficients are real for even velocity and purely imaginary for odd.
    modes = [((1, 0, 0), (0, 1, 0)), ((0, 1, 0), (0, 0, 1)),
             ((1, 1, 0), (0, 0, 1)), ((1, 1, 1), (1, -1, 0)),
             ((0, 0, 1), (1, 1, 0))]
    out = {}
    for (k, v), w in zip(modes, weights):
        assert not dot(k, v)
        for sign in (-1, 1):
            out[tuple(sign*j for j in k)] = tuple(t*w*(sign*1j if odd else 1) for t in v)
    return out


def terms(x, y, z):
    direct = first = middle = last = 0
    for (k, a), (l, b) in product(x.items(), y.items()):
        m = tuple(-r-s for r, s in zip(k, l))
        if m not in z:
            continue
        c = z[m]
        # The three alternate forms use integration by parts in slot 1, 2 or 3.
        direct -= 1j * dot(k, m)*dot(a, l)*dot(b, c)
        first += 1j * dot(m, m)*dot(a, l)*dot(b, c)
        middle += 1j * dot(k, m)*dot(a, m)*dot(b, c)
        last += 1j * (dot(k, k)+dot(k, l))*dot(a, l)*dot(b, c)
    return direct, first, middle, last


class InversionBudget(unittest.TestCase):
    def test_parity_and_parts(self):
        a = field(False, (2, -1, 3, 1, 4))
        b = field(True, (1, 2, 1, -2, 1))
        u = {k: tuple(v+w for v, w in zip(a[k], b[k])) for k in a}
        self.assertEqual(terms(a, a, a)[0], 0)
        total = 0
        for xyz in product((a, b), repeat=3):
            direct, first, middle, last = terms(*xyz)
            self.assertEqual(direct, middle)
            self.assertEqual(direct, last)
            if xyz[1] is xyz[2]:
                self.assertEqual(direct, first)
            if sum(x is a for x in xyz) % 2:
                self.assertEqual(direct, 0)
            total += direct
        self.assertEqual(terms(u, u, u)[0], total)
        self.assertNotEqual(total, 0)

    def test_even_snapshot_can_source_odd_motion(self):
        a = field(False, (1, 1, 0, 0, 0))
        # The (1,1,0) coefficient of (A·grad)A is i times the z unit vector,
        # perpendicular to that wave vector, so pressure cannot remove it.
        wave = (1, 1, 0)
        conv = [0j]*3
        for (k, v), (l, w) in product(a.items(), repeat=2):
            if tuple(r+s for r, s in zip(k, l)) == wave:
                for i in range(3):
                    conv[i] += 1j*dot(v, l)*w[i]
        self.assertEqual(conv, [0, 0, 1j])
        self.assertEqual(dot(conv, wave), 0)
