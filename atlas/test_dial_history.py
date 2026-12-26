"""Compare entire records in both directions, using the original physical sensors."""
from math import gcd
import unittest


class History(unittest.TestCase):
    def test_all_phases(self):
        for n in range(3, 26):
            for m in range(1, n//2+1):
                readings = [(x < n, (x-m) % (2*n) < n) for x in range(2*n)]
                for d in range(m+1, n):
                    period = 2*n // gcd(2*n, d)
                    def record(x, step):
                        return tuple(readings[(x+t*step) % (2*n)] for t in range(period))
                    backwards = {record(y, -d) for y in range(2*n)}
                    hidden = [x for x in range(2*n) if record(x, d) in backwards]
                    g = gcd(n, d)
                    self.assertEqual(hidden, [x for x in range(2*n) if x % g >= m])
                    self.assertEqual(len(hidden), 2*n*max(0, g-m)//g)


if __name__ == '__main__':
    unittest.main()
