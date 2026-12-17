"""Exact three-bit direction experiment with signal-dependent errors."""
import unittest
from fractions import Fraction as F
from collections import Counter


def experiment(forward, shared_bits):
    p = F(3,4) if forward else F(1,2)
    odd = F(244,1000)
    overlap = p*odd if shared_bits else (F(1,8) if forward else F(0))
    errors, output = Counter(), Counter()
    for x in range(8):
        plus = x.bit_count()%2 == 0
        mass = p if plus else 1-p
        cross = overlap if plus else odd-overlap
        for e in range(8):
            k = e.bit_count()
            base = F(9**(3-k),1000)
            weight = base/4*(cross/odd if k%2 else (mass-cross)/(1-odd))
            assert weight >= 0
            errors[e] += weight
            output[x^e] += weight
    return errors, output


class PhaseCoupling(unittest.TestCase):
    def test_matched_noise(self):
        for shared in (True,False):
            f,r = [experiment(d,shared) for d in (True,False)]
            for errors,out in (f,r):
                self.assertEqual(errors,{e:F(9**(3-e.bit_count()),1000) for e in range(8)})
                self.assertEqual(sum(out.values()),1)
            best = sum(max(f[1][i],r[1][i]) for i in range(8))/2
            self.assertEqual(best,F(564,1000) if shared else F(1,2))
            if not shared:
                self.assertEqual(f[1],r[1])


def quantized(n, forward):
    """Joint readout on equal bins of X, U=2Y and Z, starting at -1/4."""
    from itertools import product
    assert n in (4,8)
    q = F(244,1000)
    c = F(2,n)
    pos = F(1,2)-c*F(3,4)
    neg = 1-c-pos
    z = max(F(0),(1-c)*q-F(1,8))
    errors, output = Counter(), Counter()
    for i,j,k in product(range(n), repeat=3):
        compatible = (k-j+i)%n in (n//4-1,n//4)
        if forward and not compatible:
            continue
        mass = F(1,2*n*n if forward else n**3)
        x = 4*(i>=n//2)+2*(j>=n//2)+(k>=n//2)
        plus = x.bit_count()%2 == 0
        if compatible:
            odd = q*4/3 if plus else F(0)
        else:
            odd = z/pos if plus else ((1-c)*q-z)/neg
        assert 0<=odd<=1
        for e in range(8):
            h = e.bit_count()
            w = mass*F(9**(3-h),1000)*(odd/q if h%2 else (1-odd)/(1-q))
            errors[e] += w
            output[x^e] += w
    return errors, output


class FiniteResolution(unittest.TestCase):
    def test_joint_grid(self):
        for n,acc in [(4,F(503,1000)),(8,F(1,2))]:
            a,b = [quantized(n,d) for d in (True,False)]
            for errors,out in (a,b):
                self.assertEqual(errors,{e:F(9**(3-e.bit_count()),1000) for e in range(8)})
                self.assertEqual(sum(out.values()),1)
            self.assertEqual(sum(max(a[1][i],b[1][i]) for i in range(8))/2,acc)
            self.assertEqual(a[1]==b[1],n==8)


def six_bins(forward):
    """A common joint channel on the six-bin grid. No direction input."""
    from itertools import product
    q = F(244,1000)
    errors, output = Counter(), Counter()
    for i,j,k in product(range(6), repeat=3):
        h = (k-j+i)%6
        x = 4*(i>=3)+2*(j>=3)+(k>=3)
        plus = x.bit_count()%2 == 0
        mass = F((1,6,1,0,0,0)[h],288) if forward else F(1,216)
        if h==1 and plus:
            odd = q/F(7,12)
        elif h>=3:
            odd = ((q-F(1,8)-q*F(2,9))/F(32,216) if plus
                   else F(1,8)/F(76,216))
        else:
            odd = F(0)
        assert 0<=odd<=1
        for e in range(8):
            b = e.bit_count()
            weight = mass*F(9**(3-b),1000)*(odd/q if b%2 else (1-odd)/(1-q))
            errors[e] += weight
            output[x^e] += weight
    return errors, output


class SixBins(unittest.TestCase):
    def test_erase(self):
        for forward in (False,True):
            errors,out = six_bins(forward)
            self.assertEqual(errors,{e:F(9**(3-e.bit_count()),1000) for e in range(8)})
            self.assertEqual(out,{x:F(494 if x.bit_count()%2 else 506,4000)
                                  for x in range(8)})


class LocalPhase(unittest.TestCase):
    def test_peak_flips(self):
        self.check_local(False,F(532,1000))

    def test_shifted_flips(self):
        self.check_local(True,F(1037,2000))

    def check_local(self,shifted,expected):
        from itertools import product
        def flip(i):
            return int(i%20 in (9,10))
        outputs = []
        for forward in (True,False):
            errors, out = Counter(), Counter()
            cells = 3200 if forward else 64000
            for i,j in product(range(40), repeat=2):
                ks = [(j-i+h)%40 for h in (9,10)] if forward else range(40)
                for k in ks:
                    x = 4*(i>=20)+2*(j>=20)+(k>=20)
                    # Bin distance from the nearest absolute cosine peak.
                    band = min(abs(k%20-9),abs(k%20-10))
                    tickets = {1:4,2:6}.get(band,0) if shifted else 1
                    for last,w in ((0,10-tickets),(1,tickets)):
                        e = 4*flip(i)+2*flip(j)+last
                        errors[e] += w
                        out[x^e] += w
            self.assertEqual(errors,{e:cells*10*9**(3-e.bit_count())//1000
                                     for e in range(8)})
            outputs.append([F(out[i],10*cells) for i in range(8)])
        self.assertEqual(sum(map(max,*outputs))/2,expected)


class TranslatedWindows(unittest.TestCase):
    def test_private_grid(self):
        # 400 bins per phase. Only the third sensor uses a private coin.
        def hit(i,shift):
            return int((i-shift)%200 in range(90,110))
        errors, outputs = Counter(), Counter()
        for i in range(400):
            for j in range(400):
                pair = 4*hit(i,7)+2*hit(j,-7)
                for k in ((j-i+99)%400,(j-i+100)%400):
                    clean = 4*(i>=200)+2*(j>=200)+(k>=200)
                    for shift,tickets in ((7,16),(8,1)):
                        e = pair+hit(k,shift)
                        errors[e] += tickets
                        outputs[clean^e] += tickets
        total = 400*400*2*17
        self.assertEqual(errors,{e:total*9**(3-e.bit_count())//1000 for e in range(8)})
        # The reverse law is uniform by independent phases and half-turn symmetry.
        best = sum(max(F(outputs[x],total),F(1,8)) for x in range(8))/2
        expected = F(5105,10000)+4*(3*F(7,400)**2+F(15,17*400**2))
        self.assertEqual(best,expected)
        self.assertLess(best,F(5142,10000))
