"""Check global schedules and the unordered readout independently."""
from itertools import product
import unittest


def update(n, a, x, opened):
    y = (x+1) % n
    return y if opened else {a: 0, 0: a}.get(y, y)


class FoldWrite(unittest.TestCase):
    def test_uniform_schedules(self):
        for n in range(3, 14):
            for a in range(1, n//2+1):
                best = [0]*9
                for actions in product((False, True), repeat=8):
                    image = list(range(n))
                    for pulse in actions:
                        image = [update(n, a, x, pulse) for x in image]
                    self.assertEqual(len(set(image)), n)
                    flips = sum((x < a) != (y < a) for x, y in enumerate(image))
                    k = sum(actions)
                    best[k] = max(best[k], flips)
                for t in range(9):
                    self.assertEqual(max(best[:t+1]), 2*min(a,t))

    def test_hold_read_and_write(self):
        for n in range(3, 46):
            for a in range(1, n//2+1):
                def snap(x):
                    return frozenset((x % n, (a-x) % n))

                reader = {}
                for x in range(n):
                    y = update(n, a, x, False)
                    self.assertEqual(x < a, y < a)
                    self.assertEqual(snap(y), snap(x+1))
                    link = frozenset((snap(x), snap(x+1)))
                    self.assertEqual(reader.setdefault(link, x < a), x < a)
                for t in range(a+1):
                    changed = {x for x in range(n) if (x < a) != ((x+t) % n < a)}
                    self.assertEqual(changed, set(range(a-t,a)) | set(range(n-t,n)))
                if n == 2*a+1:
                    self.assertEqual(set(range(n))-changed, {a})

    def test_exact_budget_can_overshoot(self):
        self.assertEqual([update(3,1,x,True) for x in range(3)], [1,2,0])
        self.assertTrue(all((x+3) % 3 == x for x in range(3)))
