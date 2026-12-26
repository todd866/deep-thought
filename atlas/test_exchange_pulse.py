"""Exact microscopic counts and repeated exchanges without private markers."""
from collections import Counter
from fractions import Fraction
from itertools import product
import unittest

PATH = ((0, 1), (1, 2))
TRIANGLE = PATH + ((0, 2),)
RING = PATH + ((2, 3), (3, 0))
CUBE = tuple((x, x ^ i) for x in range(8) for i in (1, 2, 4) if not x & i)


def defects(slots, x):
    return {v for e, val in zip(slots, x) if val is None for v in e}


def step(slots, x, y):
    # Leave a blank at a port exactly when both incident stars are full
    # in y and this port held the same bit at x and y.
    blocked = defects(slots, y)
    def turn(e, old, mid):
        if any(v in blocked for v in e):
            assert old is not None
            return 1 - old
        if old is None:
            return mid
        return None if old == mid else old
    return y, tuple(map(turn, slots, x, y))


def histories(edges, m):
    slots = edges * m
    states = tuple(product((None, 0, 1), repeat=len(slots)))
    holes = {x: defects(slots, x) for x in states}
    return {(x, y) for x in states for y in states if holes[x].isdisjoint(holes[y])}


def clusters(n, edges, mask):
    classes = [{v} for v in range(n)]
    for i, (u, v) in enumerate(edges):
        if mask >> i & 1:
            merged = classes[u] | classes[v]
            for w in merged:
                classes[w] = merged
    return classes


def counts(n, edges, m):
    for mask in range(1 << len(edges)):
        components = clusters(n, edges, mask)
        active = bin(mask).count('1')
        isolated = sum(len(c) == 1 for c in components)
        k = len(set(map(frozenset, components)))
        base = (6**m - 4**m)**active * 4**(m * (len(edges) - active))
        yield mask, components, base * 2**(k-isolated), base * 2**k


class ExchangePulseTests(unittest.TestCase):
    def test_enumerate_every_admitted_pair(self):
        for n, edges, m in ((3, PATH, 2), (3, TRIANGLE, 1), (4, RING, 1)):
            raw = Counter()
            pulse = 0
            slots = edges * m
            for x, y in histories(edges, m):
                left, right = defects(slots, x), defects(slots, y)
                mask = 0
                for j, pair in enumerate(zip(x, y)):
                    if None in pair:
                        mask |= 1 << (j % len(edges))
                raw[mask] += 1
                def sign(v):
                    return int(v in left) - int(v in right)
                pulse += sign(0) * sign(n-1)
            rows = list(counts(n, edges, m))
            self.assertEqual(raw, {mask: w for mask, _, w, _ in rows})
            self.assertEqual(pulse, sum(w for _, c, w, _ in rows if n-1 in c[0]))

    def test_dominance_and_failure_of_positive_association(self):
        for n, edges in ((3, PATH), (3, TRIANGLE), (4, RING), (8, CUBE)):
            for m in (1, 2):
                rows = list(counts(n, edges, m))
                def connected(col):
                    return Fraction(sum(r[col] for r in rows if n-1 in r[1][0]),
                                    sum(r[col] for r in rows))
                self.assertGreaterEqual(connected(2), connected(3))
        a, b, c, d = [r[2] for r in counts(3, PATH, 1)]
        self.assertLess(a*d, b*c)  # Cannot apply FKG to the new law itself.

    def test_permutation_time_reversal_and_lag(self):
        for edges, m in ((((0, 1),), 1), (PATH, 2), (TRIANGLE, 1), (RING, 1)):
            slots = edges * m
            pairs = histories(edges, m)
            seen = set()
            lag = power = drift = 0
            for x, y in pairs:
                _, z = step(slots, x, y)
                seen.add((y, z))
                self.assertEqual(step(slots, z, y), (y, x))
                a, b, c = (int(0 in defects(slots, state)) for state in (x, y, z))
                lag += (a-b)*(b-c)
                power += (a-b)**2
                drift += a-b
            self.assertEqual(seen, pairs)
            self.assertEqual(drift, 0)
            self.assertGreater(power, 0)
            self.assertLessEqual(2*lag, -power)
            self.assertGreaterEqual(lag, -power)

    def test_sharp_stationary_endpoints(self):
        for cycle, expected in (((1, 0), -1), ((1, 0, 0), Fraction(-1, 2))):
            p = [a-b for a, b in zip(cycle, cycle[1:]+cycle[:1])]
            lag = sum(a*b for a, b in zip(p, p[1:]+p[:1]))
            self.assertEqual(Fraction(lag, sum(a*a for a in p)), expected)

    def test_neighbour_gate(self):
        slots = ((0, 1), (1, 2), (2, 3))
        for a, b in product((0, 1), repeat=2):
            x, y = (0, 0, 0), (None if a else 1, 0, None if b else 1)
            _, z = step(slots, x, y)
            self.assertEqual(z[1] is None, not (a or b))
            self.assertEqual(step(slots, z, y), (y, x))

    def test_single_slot_orbit(self):
        x, y = (0,), (0,)
        trace = []
        for _ in range(6):
            trace.append(x[0])
            x, y = step(((0, 1),), x, y)
        self.assertEqual(trace, [0, 0, None, 1, 1, None])
        self.assertEqual((x, y), ((0,), (0,)))

    def test_delayed_cross_moment(self):
        # Across an entire uniform ensemble, including the reversed orbits.
        # The 2-slot pair has nonzero equal-time bias above the threshold.
        for edges, m in ((((0, 1),), 2), (PATH, 2), (TRIANGLE, 1)):
            slots = edges * m
            pairs = histories(edges, m)
            fwd, rev = [0] * 5, [0] * 5
            product_sum = 0
            for pair in pairs:
                a, b = [], []
                for _ in range(5):
                    left, right = (defects(slots, z) for z in pair)
                    a.append(int(0 in left) - int(0 in right))
                    b.append(int(1 in left) - int(1 in right))
                    pair = step(slots, *pair)
                self.assertLessEqual(abs(sum(a)), 1)
                self.assertLessEqual(abs(sum(b)), 1)
                product_sum += sum(a)*sum(b)
                for k in range(5):
                    fwd[k] += a[0]*b[k]
                    rev[k] += b[0]*a[k]
            self.assertEqual(fwd, rev)
            self.assertEqual(product_sum,
                             5*fwd[0] + sum(2*(5-k)*fwd[k] for k in range(1, 5)))
            if len(edges) == 1:
                self.assertGreater(1000*fwd[0], 376*len(pairs))
            if 1000*fwd[0] > 376*len(pairs):
                self.assertLess(1000*min(fwd[1:]), -44*len(pairs))
