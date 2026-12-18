from math import lcm
from unittest import TestCase
from atlas.dyadic_probes import schedule, witness, lower_bound
from atlas.test_dyadic_record import bit


class Probes(TestCase):
    def test_all_periods(self):
        for s in [*range(3,250),999,10000,393216]:
            probes = set(schedule(s))
            self.assertLessEqual(3*max(probes),5*s)
            self.assertGreaterEqual(len(probes),lower_bound(s))
            for p in range(3,s+1,3):
                x,y = witness(s,p)
                self.assertTrue(x in probes and y in probes)
                self.assertEqual(y-x,p)
                self.assertNotEqual(bit(x),bit(y))

    def test_sharp_deadline(self):
        for k in range(24):
            m = 1<<k
            self.assertEqual(max(schedule(3*m)),5*m)

    def test_long_wait(self):
        for s in range(3,150):
            periods = range(3,s+1,3)
            x = lcm(*periods)
            self.assertNotEqual(bit(x),bit(2*x))
            for p in periods:
                self.assertEqual(x%p,2*x%p)
