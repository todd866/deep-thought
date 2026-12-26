import itertools
import unittest


def stamp(f, x, loops):
    for _ in range(2*loops+1):
        x = f[x]
    return x


def trace(f, x, ds):
    out = []
    for d in ds:
        x = stamp(f, x, d)
        out.append(x)
    return out


class PulseGaps(unittest.TestCase):
    def test_optimal_maps_are_cycles(self):
        for b in range(5):
            m = b+1+b%2
            hits = 0
            for f in itertools.product(range(m), repeat=m):
                seen = set()
                x = 0
                while x not in seen:
                    if len({stamp(f, x, i) for i in range(b+1)}) != b+1:
                        break
                    seen.add(x)
                    x = f[x]
                else:
                    hits += 1
                    self.assertEqual((len(seen), x), (m, 0))
            self.assertGreater(hits, 0)

    def test_all_small_clocks(self):
        # Any selected start can be relabelled 0. Include noninvertible maps.
        for m in range(1, 7):
            b = m if m%2 else m-1
            for f in itertools.product(range(m), repeat=m):
                seen = {}
                for d in range(b+1):
                    y = stamp(f, 0, d)
                    if y in seen:
                        i = seen[y]
                        self.assertEqual(trace(f, 0, [i,d]), trace(f, 0, [d,i]))
                        break
                    seen[y] = d
                else:
                    self.fail((m, f))

    def test_optimal_wheel(self):
        for b in range(32):
            m = b+1+b%2
            wheel = [(i+1)%m for i in range(m)]
            for x in range(m):
                self.assertEqual(len({stamp(wheel, x, i) for i in range(b+1)}), b+1)
            for i, j in itertools.product(range(b+1), repeat=2):
                t = [0]+trace(wheel, 0, [i,j])
                if m > 1:
                    inv = pow(2, -1, m)
                    self.assertEqual([((y-x-1)*inv)%m for x,y in zip(t,t[1:])], [i,j])

    def test_timed_inverse(self):
        rows = ['']
        for _ in range(18):
            rows = [w+c for w in rows for c in '+-' if not (c == '-' and w.endswith('-'))]
            for w in rows:
                x = high = 0
                recovered = ''
                for c in w:
                    x += 1 if c == '+' else -1
                    pulse = x > high
                    high = max(high, x)
                    recovered += '+' if pulse or recovered.endswith('-') else '-'
                self.assertEqual(recovered, w)


if __name__ == '__main__':
    unittest.main()
