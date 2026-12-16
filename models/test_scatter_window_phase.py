"""Two noisy scans. Compare exact load arithmetic with a forward line simulation."""
from decimal import Decimal, localcontext
from fractions import Fraction as F
import unittest

if __package__:
    from .scatter_check import Line
    from .test_scatter_pairs import paired
else:
    from scatter_check import Line
    from test_scatter_pairs import paired


def reference(i):
    return F(1, 2 * 4**i)


def construction(n, phase, fraction=F(1)):
    """Indices n-2, n and n+2 absorb all the changes in squared load."""
    b, c = reference(n), reference(n+2)
    d, t = (b-c)/2, (b+c)/2
    r = t*fraction
    cos, sin = phase
    assert cos*cos + sin*sin == 1
    x = [reference(i) for i in range(n+5)]
    y = [F()]*len(x)
    x[n-2] -= c
    y[n-2] = 2*t-r
    x[n], y[n] = r*cos*cos, r*sin*sin
    x[n+2], y[n+2] = F(), c
    return x, y, d, t


def errors(x, y):
    incoming = [v-reference(i) for i, v in enumerate(x)]
    first = [a+b for a, b in zip(incoming, y, strict=True)]
    # The outgoing cell from i+2 moved away. Its load is no longer
    # included with the incoming one from i+2.
    second = [incoming[0]+incoming[1]]
    second += [a+b for a, b in zip(incoming[2:], y)]
    return first, second


def line(x, y, n, phase):
    # Convert 90-digit approximations to rationals. Every operation
    # after the initial square roots uses the original exact update.
    def root(load):
        with localcontext() as ctx:
            ctx.prec = 90
            return F((Decimal(load.numerator)/(2*load.denominator)).sqrt())

    incoming, outgoing = [], []
    for i, (u, v) in enumerate(zip(x, y, strict=True)):
        a, b = root(u), root(v)
        if i == n:
            a *= -1 if phase[0] < 0 else 1
            b *= -1 if phase[1] < 0 else 1
        mean = F(1, 2**(i+1))
        incoming.append((a-mean, a+mean))
        outgoing.append((b, b))
    result = Line((F(7), F(-3)), incoming)
    result.outgoing.extend(reversed(outgoing))
    return result


PHASES = [(F(a, den), F(b, den)) for a, b, den in
          ((1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1),
           (3, 4, 5), (-3, 4, 5), (-3, -4, 5), (3, -4, 5))]


class TwoNoisyScanTests(unittest.TestCase):
    def test_full_circle_and_contraction(self):
        for n in (2, 3, 4, 9, 17):
            b = reference(n)
            for fraction in (F(1), F(1, 2), F()):
                for phase in PHASES:
                    x, y, d, t = construction(n, phase, fraction)
                    self.assertEqual(sum(x)+sum(y), sum(map(reference, range(len(x)))))
                    first, second = errors(x, y)
                    self.assertEqual(max(map(abs, first)), b-fraction*t)
                    self.assertLessEqual(max(map(abs, second)), d)
                    self.assertEqual(d, F(15, 32)*b)
                    self.assertEqual(x[n]+y[n], fraction*t)
                    if not fraction:
                        self.assertEqual((x, y), construction(n, PHASES[0], F())[:2])

    def test_forward_update(self):
        tolerance = F(1, 10**80)
        for n in (2, 3, 5, 12):
            for phase in PHASES:
                x, y, _, _ = construction(n, phase)
                base = line(list(map(reference, range(len(x)))), [F()]*len(x), n, PHASES[0])
                other = line(x, y, n, phase)
                for predicted in errors(x, y):
                    self.assertEqual(other.v, base.v)
                    self.assertLess(abs(other.energy()-base.energy()), tolerance)
                    for a, b, change in zip(paired(other), paired(base), predicted, strict=True):
                        self.assertLess(abs(a-b-change), tolerance)
                    base.step()
                    other.step()

    def test_just_below_the_lower_endpoint(self):
        for n in (2, 3, 20):
            b, c = reference(n), reference(n+2)
            d = (b-c)/2
            eps = d*(1-F(1, 10**50))
            # At X_n = 0 the first scan needs Y_n ≥ B−ε. The second
            # requires Y_n ≤ C+ε even at the minimum X_{n+2} = 0.
            self.assertGreater(b-eps, c+eps)
            self.assertEqual(b-d, c+d)


if __name__ == "__main__":
    unittest.main()
