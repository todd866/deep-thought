from fractions import Fraction as F
from itertools import zip_longest
from unittest import TestCase
from unittest.mock import patch

from models.observer_compact import BITS, DRIFT, EPS, PHASES, SIZE, UNIT, design, recover, sine
from models.test_observer_projection import fixtures


def simulate(coeff, adversary):
    calls = 0
    c = tuple(map(F,coeff))
    amplitudes = {t:sine(t)*(2+sum(x*sine(t*2**j) for j,x in enumerate(c))) for t in PHASES}
    def ask(t,h):
        nonlocal calls
        y = amplitudes[t]
        shift = adversary(calls,t,h,y)
        calls += 1
        # Leave room for the simulated signal's sine approximation.
        return y >= h + shift*(DRIFT-6*UNIT)
    reconstruction = recover(ask)
    error = sum(abs(x-y) for x,y in zip_longest(c,reconstruction,fillvalue=F(0)))
    return calls,error/EPS


class Compact(TestCase):
    def test_certificate(self):
        _,gain,defect,bound = design()
        self.assertLess(gain,43)
        self.assertLess(defect,F(1,10**13))
        self.assertLess(bound,F(83,100)*EPS)
        self.assertEqual(len(set(PHASES)),SIZE)

    def test_reject_bad_inverse(self):
        design.cache_clear()
        with patch("models.observer_compact._candidate",return_value=((F(0),)*SIZE,)*SIZE):
            with self.assertRaises(ArithmeticError):
                design()

    def test_run(self):
        for name,c,shift in fixtures():
            with self.subTest(name=name):
                calls,ratio = simulate(c,shift)
                self.assertEqual(calls,BITS*SIZE)
                self.assertLessEqual(ratio,design()[-1]/EPS)


if __name__ == "__main__":
    print("bound",float(design()[-1]/EPS))
    for name,c,shift in fixtures():
        count,ratio = simulate(c,shift)
        print(name,count,float(ratio))
