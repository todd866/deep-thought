from collections import Counter
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from . import square_seed, square_moments as model
else:
    import square_seed
    import square_moments as model


class MomentTests(unittest.TestCase):
    def test_original_two_bits(self):
        xs = (F(-3, 5), F(4, 5))
        for word, p in square_seed.hidden_law(*xs).items():
            self.assertEqual(model.probability(xs, word), p)

    def test_power_and_polynomial_recovery(self):
        for xs in ((0,), (F(-2, 3), F(2, 3)), (0, 0, 1),
                   tuple(F(i-4, 10) for i in range(11))):
            d = len(xs)
            ps = [model.probability(xs, (1,)*(2*k)) for k in range(1, d+1)]
            self.assertEqual(model.powers(d, ps),
                             tuple(sum(x**(2*k) for x in xs) for k in range(1, d+1)))
            expected = [F(1)]
            for x in xs:
                expected = [a-x*x*b for a,b in zip(expected+[0], [0]+expected)]
            self.assertEqual(model.polynomial(d, ps), tuple(expected))

    def test_late_distinction(self):
        a, b = [tuple(F(x, 16) for x in triple)
                for triple in ((1, 9, -10), (5, 6, -11))]
        for word in product((0, 1), repeat=5):
            self.assertEqual(model.probability(a, word), model.probability(b, word))
        self.assertNotEqual(model.probability(a, (1,)*6), model.probability(b, (1,)*6))
        self.assertEqual(sum(model.probability(a, w) for w in product((0, 1), repeat=6)), 1)

    def test_four_circles(self):
        edges = model.critical_graph()
        degree = Counter(v for e in edges for v in e)
        self.assertEqual(set(degree.values()), {4})
        self.assertEqual((len(degree), len(edges)), (12, 24))
        seen = {edges[0][0]}
        while True:
            new = seen | {v for e in edges if seen.intersection(e) for v in e}
            if new == seen:
                break
            seen = new
        self.assertEqual(seen, set(degree))
        self.assertEqual(len(edges)-len(seen)+1, 13)
        normals = [(1, a, b) for a, b in product((-1, 1), repeat=2)]
        for u, v in edges:
            self.assertEqual(sum(all(sum(a*b for a,b in zip(w,n)) == 0
                                     for w in (u,v)) for n in normals), 1)
