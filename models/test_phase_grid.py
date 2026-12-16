"""Check the menu formula without using the inverse construction for the census."""
from fractions import Fraction as F
from itertools import product
import unittest

if __package__:
    from .phase_choice import apply_pulses, observe, section, state, step, undo
    from .phase_grid import (alphabet_distance, block, calibrated_pulse, calibrated_symbol,
                             capacity, commands, correct, distance, parameters, radius, syndrome, tracking_pulse)
else:
    from phase_choice import apply_pulses, observe, section, state, step, undo
    from phase_grid import (alphabet_distance, block, calibrated_pulse, calibrated_symbol,
                             capacity, commands, correct, distance, parameters, radius, syndrome, tracking_pulse)


def image(k, n):
    seen = set()
    for pulses in product(range(n), repeat=k):
        v = (0,)*k
        for p in pulses:
            v = v[1:]+((sum(v)+p)%n,)
        out = []
        for _ in range(k):
            out.append((k-1)*(sum(v)-v[0])%n)
            v = v[1:]+(sum(v)%n,)
        seen.add(tuple(out))
    return seen


class GridTests(unittest.TestCase):
    def test_census(self):
        for k in range(2, 6):
            for n in range(1, 11 if k < 5 else 7):
                r, g = parameters(k, n)
                actual = image(k, n)
                expected = {tuple(x*(n//r) for x in z)
                            for z in product(range(r), repeat=k) if syndrome(z)%g == 0}
                self.assertEqual(actual, expected)
                self.assertEqual(len(actual), capacity(k, n))

    def test_decoder(self):
        for k, n in [(2, 5), (3, 4), (4, 9), (5, 8), (5, 16)]:
            r, _ = parameters(k, n)
            for symbols in product(range(r), repeat=k):
                moves = commands(symbols, n)
                self.assertTrue(all(0 <= p < 1 and (p*n)%1 == 0 for p in moves))
                delta = observe(apply_pulses((F(0),)*k, moves))
                self.assertEqual(delta, tuple(F(z, r) for z in correct(symbols, n)))

    def test_repeated_deadlines(self):
        for k in range(2, 9):
            for n in (1, 3, 4, 6, 8, 9, 10, 12, 17, 27, 36, 49, 64):
                x = state(F(i*i+1, 73) for i in range(k))
                for _ in range(7):
                    x = apply_pulses(x, block(observe(x), n))
                    self.assertLessEqual(distance(observe(x)), radius(k, n), (k, n))

    def test_worst_cases(self):
        for k, n in [(3, 2), (3, 4), (4, 8), (4, 9), (5, 16), (7, 36), (7, 12)]:
            r, g = parameters(k, n)
            target = (F(0),)*(k-1)+(F(1, 2*r) if g == 1 else F(1, r),)
            x = section(target)
            for _ in range(k):
                x = undo(x)
            y = apply_pulses(x, block(observe(x), n))
            self.assertEqual(distance(observe(y)), radius(k, n))

    def test_refinements(self):
        for k in range(2, 14):
            for n in range(1, 35):
                for m in (2, 3, 5):
                    self.assertLessEqual(radius(k, n*m), radius(k, n))
        self.assertEqual((capacity(4, 8), capacity(4, 9)), (4096, 27))
        self.assertEqual((radius(4, 8), radius(4, 9)), (F(1,16), F(1,3)))

    def test_checkpoint_excursion(self):
        x = state([F(1, 5), 0, 0, 0])
        for _ in range(3):
            errors = []
            for pulse in block(observe(x), 8):
                x = step(x, pulse)
                errors.append(distance(observe(x)))
            self.assertEqual(errors[-1], F(1, 20))
        self.assertEqual(errors[-2], F(1, 2))

    def test_adjacent_obstruction(self):
        x = section((F(1, 40),)*4)
        self.assertEqual(min(distance(observe(step(x, F(a, 8)))) for a in range(8)), F(1, 10))
        for k, n in [(3, 5), (4, 8), (4, 10), (5, 7)]:
            r, _ = parameters(k, n)
            c = F(1, (k+1)*r)
            x = section((c,)*k)
            self.assertTrue(all(distance(observe(step(x, F(j, n)))) >= k*c for j in range(n)))

    def test_prescribed_orbit(self):
        for k in range(2, 9):
            for n in (1, 2, 3, 8, 9, 19):
                x = state(F(i+1, 31) for i in range(k))
                target = state(F(i, k-1) for i in range(k))
                for tick in range(1, 6*k+1):
                    pulse = tracking_pulse(x, target, n)
                    self.assertIn(pulse*n, range(n))
                    x, target = step(x, pulse), step(target)
                    if tick >= k:
                        self.assertLessEqual(distance([u-v for u, v in zip(x, target)]),
                                             F(1, 2*n))

    def test_no_common_orbit(self):
        x = state([F(1, 101), 0, 0, 0])
        candidates = list(product([F(i, 3) for i in range(3)], repeat=4))
        counts = []
        for tick in range(1, 13):
            x = step(x)
            candidates = list(map(step, candidates))
            if tick >= 4:
                # Multiplying by eight erases every allowed pulse history.
                candidates = [y for y in candidates
                              if distance([8*(u-v) for u, v in zip(x, y)]) <= F(1, 3)]
                counts.append(len(candidates))
        self.assertEqual(counts, [16, 11, 8, 5, 4, 3, 2, 1, 0])

    def test_calibrated_tracking(self):
        for k in range(2, 9):
            for n in (1, 2, 5, 8, 9, 10, 16, 27, 193):
                r, _ = parameters(k, n)
                x = state(F(i+1, 29) for i in range(k))
                for t in range(4*k):
                    p = calibrated_pulse(k, n, calibrated_symbol(x, n))
                    self.assertEqual((p*n)%1, 0)
                    x = step(x, p)
                    if t+1 >= k:
                        self.assertLessEqual(alphabet_distance(x), F(1, 2*(k-1)*r))
                        self.assertLessEqual(distance(observe(x)), F((k-1)*2**(k-1), 2*r))
