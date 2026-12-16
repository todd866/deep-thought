"""Cross-check the exact zone solver with an independent integer-lattice search."""
from fractions import Fraction as F
import itertools
import json
import math
from pathlib import Path
import random
import subprocess
import sys
import unittest

if __package__:
    from .phase_audit import audit
else:
    from phase_audit import audit


def grid_oracle(readings, bound, error):
    # Clearing denominators makes the endpoints of every difference
    # constraint integers. Simultaneously flooring every scaled state
    # preserves all constraints and the integral endpoint displacement.
    # Thus this grid is exact, even on a boundary of zero width.
    d = math.lcm(*(x.denominator for x in [*readings, bound, error]))
    b, e = int(bound*d), int(error*d)
    samples = [int(x*d) for x in readings]
    results = set()
    for x0 in range(samples[0]-e, samples[0]+e+1):
        allowed = {x0}
        for y in samples[1:]:
            allowed = {z for x in allowed for z in range(x-b, x+b+1)
                       if (z-y+e) % d <= 2*e}
        results.update((x-x0)//d for x in allowed if (x-x0) % d == 0)
    return sorted(results)


def data(readings, bound, error):
    return dict(readings=list(map(str, readings)), bound=str(bound), error=str(error))


class PhaseAuditTests(unittest.TestCase):
    def check_readings(self, readings, bound, error, expected=None):
        report = audit(data(readings, bound, error))
        if expected is None:
            expected = grid_oracle(readings, bound, error)
        self.assertEqual(report['windings'], expected, (readings, bound, error))
        self.assertEqual(report['status'], 'impossible' if not expected else
                         'unique' if len(expected) == 1 else 'ambiguous')
        self.assertEqual(set(report['witnesses']), set(map(str, expected)))
        for k in expected:
            lift = list(map(F, report['witnesses'][str(k)]))
            self.assertEqual(len(lift), len(readings))
            self.assertEqual(lift[-1] - lift[0], k)
            for x, y in zip(lift, readings):
                self.assertLessEqual(abs(x-y-round(x-y)), error)
            for x, y in zip(lift, lift[1:]):
                self.assertLessEqual(abs(x-y), bound)
        return expected

    def test_complete_short_grid(self):
        for q in (1, 2, 3):
            for tail in itertools.product((F(0), F(1, 4), F(1, 2), F(3, 4)), repeat=q):
                for b, e in itertools.product((F(0), F(1, 4), F(1, 2), F(1)),
                                              (F(0), F(1, 8))):
                    self.check_readings([F(0), *tail], b, e)

    def test_rational_translations_and_negative_lifts(self):
        rng = random.Random(20261216)
        for _ in range(140):
            d = rng.choice((3, 4, 6, 8))
            error = F(rng.randrange((d+1)//2), d)
            bound = F(rng.randrange(d+1), d)
            readings = [F(rng.randrange(-2*d, 2*d+1), d) for _ in range(rng.randrange(2, 8))]
            self.check_readings(readings, bound, error)

    def test_endpoint_errors_may_differ(self):
        self.check_readings([F(-1, 8), F(1, 8)], F(0), F(1, 8), [0])
        self.check_readings([F(0), F(1, 4)], F(1), F(1, 10), [])
        # Endpoint intervals alone overlap, but no *single* initial lift
        # permits both a first and a final step within the bound.
        self.check_readings([F(0), F(1, 4), F(0), F(0), F(-1, 4), F(0)],
                            F(1, 12), F(1, 8), [])

    def test_sharp_boundary(self):
        # B=1/q and delta=(1/2-B)/2 in the two-piece Lean witness.
        for q in range(2, 12):
            b = F(1, q)
            e = (F(1, 2)-b)/2
            # The competing lift starts at -e, moves by -b, then
            # returns to -e. The second candidate makes one full turn.
            readings = [F(0)] + [F(1, 2) + F(j, 2*(q-1)) for j in range(q)]
            result = self.check_readings(readings, b, e)
            self.assertTrue({0, 1} <= set(result))
            if e:
                self.assertLessEqual(len(audit(data(readings, b, e/2))['windings']), 1)
            self.assertLessEqual(len(audit(data(readings, b/2, e))['windings']), 1)

    def test_bad_input_and_cli(self):
        cli = Path(__file__).with_name('phase_audit.py')
        for packet, expected in ((data([0, '1/4', '1/2', '3/4', 1], '1/4', 0), 0),
                                 (data([0, '1/2', 0], '1/2', 0), 1),
                                 (data([0, '1/2'], 1, 0), 2),
                                 (data([0], 1, 0), 3)):
            p = subprocess.run([sys.executable, '-B', str(cli)], capture_output=True,
                               input=json.dumps(packet), text=True, check=False)
            self.assertEqual(p.returncode, expected, p.stderr)
        for bad in (True, None, 0.5, '1/0', '1e999999', '0/2/3'):
            with self.assertRaises(ValueError):
                audit(dict(data([0, 0], 0, 0), error=bad))


if __name__ == '__main__':
    unittest.main()
