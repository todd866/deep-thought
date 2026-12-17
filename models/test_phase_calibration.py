from fractions import Fraction as F
from itertools import product
import unittest
from models.phase_calibration import certified, FACTORS, power_certificate


class Calibration(unittest.TestCase):
    def test_exact_comparison(self):
        for counts in product((0,1,100,1199,1200,1500),repeat=4):
            exact = F(1)
            for factor,c in zip(FACTORS,counts):
                exact *= factor**c
            self.assertEqual(certified(counts),exact>=20)
        with self.assertRaises(ValueError):
            certified([1,-1,0,0])

    def test_null_and_power(self):
        for q,t in ((F(1,4),F(0)),(F(0),F(1,16)),(F(1,8),F(1,32))):
            for joint in (F(0),min(q,t)):
                p = (1-q-t+joint,q-joint,t-joint,joint)
                self.assertEqual(sum(a*b for a,b in zip(p,FACTORS)),1)
        self.assertTrue(power_certificate())
        self.assertTrue(power_certificate(robust=True))

    def test_marginal_null_can_cross_on_every_path(self):
        # Uniform hidden lane. Exactly one lane has Q at each tick, T is zero.
        # Continue rotating every 5000 ticks for long-run Q frequency 1/4.
        crossed = set()
        hits = [0] * 4
        n = 0
        for active, length in [(0, 1200), (1, 5000)]:
            n += length
            hits[active] += length
            self.assertEqual(sum(hits), n)
            for lane, q in enumerate(hits):
                verdict = certified([n-q, q, 0, 0])
                self.assertEqual(verdict, 401**(n-q)*397**q >= 20*400**n)
                if verdict:
                    crossed.add(lane)
        self.assertEqual(crossed, set(range(4)))
        self.assertFalse(certified([3*n, n, 0, 0]))

    def test_marginal_alternative_can_have_eight_per_thousand_power(self):
        from models.phase_calibration import LOW
        # Each row describes copies, period, and the single nonzero flag.
        rates = [[0, 0, 0, 0] for _ in range(16)]
        winners = 0
        for copies, period, flag in [(244, 4, 1), (1, 16, 2), (8, 1, 0)]:
            for offset in range(period):
                counts = [0] * 4
                for tick, row in enumerate(rates):
                    outcome = flag if tick % period == offset else 0
                    row[outcome] += copies
                    if tick < period:
                        counts[outcome] += 1
                        self.assertFalse(certified(counts))
                if flag:
                    # All later prefixes add complete periods of negative score.
                    self.assertLess(sum(x*y for x, y in zip(counts, LOW)), 0)
                else:
                    self.assertTrue(certified([1200, 0, 0, 0]))
                    winners += copies
        self.assertEqual(rates, [[755, 244, 1, 0]] * 16)
        self.assertEqual(winners, 8)

    def test_marginal_minimax_witness(self):
        alt = [F(n, 1000) for n in (755, 244, 1, 0)]
        null = [p * F(2375, 2376) for p in alt]
        null[3] += F(1, 2376)
        scores = (0, 1, 4, 5)
        for law, mean, power in [(alt, F(248, 1000), F(594, 11875)),
                                 (null, F(1, 4), F(1, 20))]:
            self.assertEqual(sum(law), 1)
            self.assertEqual(sum(p*x for p, x in zip(law, scores)), mean)
            self.assertEqual(sum(p*(5-x)/95 for p, x in zip(law, scores)), power)

    def test_single_cycle_windows(self):
        base = bytes([0])*755 + bytes([1])*244 + bytes([4])
        self.assertEqual(sum(base), 248)
        for k in (1, 2):
            edge = 2375*k*len(base)
            cycle = base*(2375*k) + bytes([5])*(1000*k)
            self.assertEqual(4*sum(cycle), len(cycle))
            for h in (1, 999, 1000, 1001, 4097):
                # Every offset of the last fully safe block agrees.
                start = edge - 1000*((h+998)//1000 + 1)
                repeated = base*(2 + h//1000)
                for i in range(1000):
                    self.assertEqual(cycle[start+i:start+i+h], repeated[i:i+h])
                self.assertEqual(cycle[edge], 5)
                self.assertEqual(cycle[-1:] + cycle[:1], bytes([5, 0]))

    def test_period_bound(self):
        from models.phase_calibration import cycle_decision
        for b in range(1, 7):
            for p in range(1, b+1):
                for w in product((0, 1, 4, 5), repeat=p):
                    expected = False if 4*sum(w) >= p else (
                        True if 1000*(w.count(1)+w.count(5)) <= 244*p
                        and 1000*(w.count(4)+w.count(5)) <= p else None)
                    self.assertIs(cycle_decision((w*(2*b))[:2*b-1], b), expected)
        with self.assertRaises(ValueError):
            cycle_decision([0, 0, 1], 2)
        gap = [0]*37 + [1]*12
        self.assertIsNone(cycle_decision((gap*2)[:-1], 49))

    def test_long_common_prefix(self):
        from models.phase_calibration import cycle_decision
        for m in (1, 3, 25):
            w = [0]*(30*m) + [1]*(10*m)
            null, alt = w*3, (w+[0]*m)*3
            self.assertEqual(null[:70*m], alt[:70*m])
            self.assertNotEqual(null[70*m], alt[70*m])
            b = 41*m
            self.assertIs(cycle_decision(null[:2*b-1], b), False)
            self.assertIs(cycle_decision(alt[:2*b-1], b), True)

    def test_corrupt_windows(self):
        from models.phase_calibration import noisy_cycle_decision as detect
        for b in range(1, 6):
            for p in range(1, b+1):
                for w in product((0, 1, 4, 5), repeat=p):
                    data = (w*(2*b))[:2*b-1]
                    self.assertIs(detect(data, b, 0), 4*sum(w) < p)
        for e in (1, 2):
            # Two extremal means. Put the errors in every tested window.
            for word, target, replacement, answer in (
                    ([0]*755+[1]*244+[4], 0, 5, True),
                    ([0]*950+[5]*50, 5, 0, False)):
                data = (word*(2+5*e))[:-1]
                for _ in range(e):
                    data[data.index(target, 1000)] = replacement
                self.assertIs(detect(data, 1000, e), answer)
        with self.assertRaises(ValueError):
            detect([0], 1, 1)

    def test_error_budget_ambiguity(self):
        alt = ([0]*755 + [1]*244 + [4])*5
        null = [5, 5] + alt[2:]
        self.assertEqual((sum(alt), sum(null)), (1240, 1250))
        for e in (1, 2, 7):
            observed = ([5] + alt[1:])*e
            for clean in (alt, null):
                self.assertEqual(sum(a != b for a, b in zip(clean*e, observed)), e)
