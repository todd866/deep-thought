"""Exercise the causal witness against policies that use earlier readings."""
from fractions import Fraction as F
from math import dist, floor, pi, sin
import unittest

from atlas.quarter_schedule import design
from atlas.test_quarter_noise import wheel


def run(total, n, d, policy):
    # Commit to the best fixed schedule's worst-case span before observing.
    span = design(total, n, d)[1]-1
    elapsed = reach = F(0)
    low, high, times = [F(0)], [F(0)], [F(0)]
    record = [wheel(.5, 0)]
    for i in range(n+1):
        fraction = policy(tuple(record)) if i < n else F(1)
        gap = (total-elapsed)*fraction
        elapsed += gap
        times.append(elapsed)
        top = reach+gap
        reach = min(top, floor(top+d)+d)
        h = min(reach, F(span))
        mean = min(F(span % 2), elapsed-h)
        low.append(mean-h)
        high.append(mean+h)
        a, b = wheel(.5, pi*low[-1]), wheel(.5, pi*high[-1])
        record.append(tuple((x+y)/2 for x, y in zip(a, b)))
    return times, record, low, high


class Feedback(unittest.TestCase):
    def test_causal_choices(self):
        d = F(1, 6)
        for n in (2, 4):
            for total in (3, 4, 5, 6):
                target = design(total, n, d)[1]-1
                schedules = set()
                for j in range(9):
                    def policy(history):
                        return F(1, 4) if sum(y[j] for y in history) > len(history)/3 else F(2, 3)

                    times, record, low, high = run(total, n, d, policy)
                    schedules.add(tuple(times))
                    self.assertEqual(high[-1]-low[-1], 2*target)
                    for path in (low, high):
                        self.assertEqual(path[-1] % 2, 0)
                        for i, t in enumerate(path):
                            self.assertLessEqual(dist(wheel(.5, pi*t), record[i]),
                                                 sin(pi*d)/2**.5 + 1e-12)
                            if i:
                                dt = times[i]-times[i-1]
                                self.assertLessEqual(abs(t-path[i-1]), dt)
                                if i <= n:
                                    self.assertEqual(dt, (total-times[i-1])*policy(record[:i]))
                self.assertGreater(len(schedules), 1)
