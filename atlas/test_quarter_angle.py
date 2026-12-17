"""Rational interval certificate for the leading angular interaction on 0 <= h <= 16."""
from itertools import combinations, product
from math import isqrt
import unittest

UNIT = 100000
SCALE = 10**14
A, D = (1,-1,1,-1), (1,1,-1,-1)


def ring(x, y):
    return [(x,y), (-y,x), (-x,-y), (y,-x)]


def coefficients(word):
    # Four times the squared radii are 4 and 1. Keep this overall factor.
    pts = ring(3,0)+ring(2,1)
    ds = [18,36,10,20,2,20,26,8]
    out = [0]*8
    for i,j in combinations(range(8),2):
        d = sum((a-b)**2 for a,b in zip(pts[i],pts[j]))
        k = 4 if i < 4 <= j else 2*(i//4)
        out[ds.index(d,k)] += word[i]*word[j]*((4 if i<4 else 1)+(4 if j<4 else 1))
    return tuple(out)


def rotate(x,k):
    return x[k:]+x[:k]


def classes():
    names = {}
    for x,y in product('AD', repeat=2):
        for k in range(4):
            word = dict(A=A,D=D)[x]+rotate(dict(A=A,D=D)[y],k)
            names.setdefault(coefficients(word),x+y+str(k))
    return names


def kernel(d, lo, hi, derivative=False):
    # Outward interval in units of SCALE. Coordinates measured in 1/UNIT.
    b = d*UNIT**2
    l, r = lo**2, hi**2
    if derivative:
        p = -120*r*r+600*b*l-225*b*b
        q = -120*l*l+600*b*r-225*b*b
        p,q = min(lo*p,hi*p),max(lo*q,hi*q)
        degree = 5
    else:
        p,q = 24*l*l-72*b*r+9*b*b,24*r*r-72*b*l+9*b*b
        degree = 4
    # Bound sqrt by consecutive integers after scaling.
    extra = 10**20
    bottom = (b+l)**degree*isqrt((b+l)*extra**2)
    top = (b+r)**degree*(isqrt((b+r)*extra**2)+1)
    factor = SCALE*extra*UNIT**(degree+1)
    return p*factor//(top if p>=0 else bottom), -((-q*factor)//(bottom if q>=0 else top))


def bounds(lo,hi,derivative=False):
    fixed = [(0,0)]*4 if derivative else [kernel(d,0,0) for d in (18,36,10,20)]
    return fixed+[kernel(d,lo,hi,derivative) for d in (2,20,26,8)]


def lower(x,y,box):
    return sum((a-b)*(l if a>=b else r) for a,b,(l,r) in zip(x,y,box))


def certify():
    names = classes()
    def visit(lo,hi):
        box = bounds(lo,hi)
        live = [x for x in names if not any(lower(y,x,box)>0 for y in names)]
        if len(live)==1 or hi-lo==1:
            yield lo,hi,tuple(names[x] for x in live)
        else:
            mid = (lo+hi)//2
            yield from visit(lo,mid)
            yield from visit(mid,hi)
    runs = []
    for l,r,n in visit(0,16*UNIT):
        if runs and runs[-1][2]==n:
            runs[-1] = runs[-1][0],r,n
        else:
            runs.append((l,r,n))
    return runs


class AngleCertificate(unittest.TestCase):
    def test_complete(self):
        balanced = [x for x in product((-1,1),repeat=4) if sum(x)==0]
        words = [x+y for x,y in product(balanced,repeat=2)]
        self.assertEqual(len(words),36)
        self.assertEqual({coefficients(w) for w in words},set(classes()))
        self.assertEqual(len(classes()),8)

    def test_direct_kernel(self):
        # Rebuild ordered interactions in 3D without the distance bins.
        from math import dist, fsum
        for height in (0, 51000, 60000, 100000, 240000, 400000):
            h = height/UNIT
            pts = [(x,y,0) for x,y in ring(3,0)]+[(x,y,h) for x,y in ring(2,1)]
            def pair(i,j):
                r = dist(pts[i],pts[j])
                cosine = (pts[i][2]-pts[j][2])/r
                return (4 if i<4 else 1)*(105*cosine**4-90*cosine**2+9)/r**5
            box = bounds(height,height)
            for a,b in product((A,D),repeat=2):
                for k in range(4):
                    word = a+rotate(b,k)
                    direct = fsum(word[i]*word[j]*pair(i,j)
                                  for i,j in product(range(8),repeat=2) if i!=j)
                    midpoint = sum(v*(l+r) for v,(l,r) in zip(coefficients(word),box))/(2*SCALE)
                    self.assertAlmostEqual(direct,midpoint,delta=2e-12)

    def test_crossings(self):
        runs = certify()
        winners = ['DD0','DD1','AA1','DD2','DD3','DD0']
        self.assertEqual([n for _,_,n in runs[::2]],[(w,) for w in winners])
        self.assertEqual(len(runs),11)
        vectors = {v:k for k,v in classes().items()}
        for i,(l,r,n) in enumerate(runs[1::2]):
            old,new = winners[i:i+2]
            self.assertEqual(set(n),{old,new})
            a,b = vectors[old],vectors[new]
            self.assertGreater(lower(a,b,bounds(l,l)),0)
            self.assertGreater(lower(b,a,bounds(r,r)),0)
            self.assertGreater(lower(b,a,bounds(l,r,True)),0)
        self.assertEqual([(l,r) for l,r,_ in runs[1::2]],
                         [(50244,50245),(51472,51474),(72024,72025),
                          (221253,221257),(260733,260738)])

    def test_tail_gap(self):
        # For h >= 16, monotonicity gives 0 < K <= 24/16^5.
        box = bounds(0,0)[:4]+[(0, (24*SCALE+16**5-1)//16**5)]*4
        for v,name in classes().items():
            if not name.startswith('DD'):
                self.assertGreater(lower(coefficients(D+D),v,box),0)


def next_kernel(d,lo,hi):
    # Sixth vertical derivative of inverse distance. Same units as kernel().
    b = d*UNIT**2
    l,r = lo**2,hi**2
    p = 720*l**3-5400*b*r*r+4050*b*b*l-225*b**3
    q = 720*r**3-5400*b*l*l+4050*b*b*r-225*b**3
    extra = 10**20
    bottom = (b+l)**6*isqrt((b+l)*extra**2)
    top = (b+r)**6*(isqrt((b+r)*extra**2)+1)
    factor = SCALE*extra*UNIT**7
    return p*factor//(top if p>=0 else bottom), -((-q*factor)//(bottom if q>=0 else top))


def correction(lo,hi):
    from fractions import Fraction as F
    a,b = F(767431,7316496), -F(36614846,166860925)
    weights = [a+b]*2+[(a+b)/4]*2+[(17*a+8*b)/20]*4
    box = [next_kernel(d,0,0) for d in (18,36,10,20)]
    box += [next_kernel(d,lo,hi) for d in (2,20,26,8)]
    return [tuple(sorted((x*t,y*t))) for t,(x,y) in zip(weights,box)]


def shifts():
    runs = certify()
    vectors = {v:k for k,v in classes().items()}
    for i in range(1,len(runs),2):
        l,r,_ = runs[i]
        a,b = [vectors[runs[j][2][0]] for j in (i-1,i+1)]
        num = correction(l,r)
        den = bounds(l,r,True)
        dl,dr = lower(b,a,den),-lower(a,b,den)
        assert dl>0
        ratios = [n/d for n in (lower(a,b,num),-lower(b,a,num)) for d in (dl,dr)]
        yield min(ratios),max(ratios)

class ShiftCertificate(unittest.TestCase):
    def test_shift_enclosures(self):
        from fractions import Fraction as F
        result = list(shifts())
        self.assertEqual(len(result),5)
        for (l,r),(a,b) in zip(result,[(3338,3340),(4187,4190),(-33987,-33985),
                                      (4784,4789),(4175,4181)]):
            self.assertTrue(F(a,10**6)<l<=r<F(b,10**6))

    def test_legendre(self):
        # Independent recurrence for the degree-six Legendre polynomial.
        from math import sqrt
        for d in (2,8,10,18,20,26,36):
            for h in (0,60000,221255,400000):
                r = sqrt(d+(h/UNIT)**2)
                t = h/UNIT/r
                prev,cur = 1,t
                for n in range(2,7):
                    prev,cur = cur,((2*n-1)*t*cur-(n-1)*prev)/n
                lo,hi = next_kernel(d,h,h)
                self.assertAlmostEqual(720*cur/r**7,(lo+hi)/(2*SCALE),delta=2e-13)


def direct_score(word, height, dilation=1):
    """All direct terms only. Floating diagnostic, not a bound on other paths."""
    from math import dist, factorial, fsum
    pts = [(x,y,0) for x,y in ring(3,0)]+[(x,y,height) for x,y in ring(2,1)]
    s = {2:1,4:767431/7316496,6:117593/95114448}
    r = {2:1,4:-36614846/166860925,6:-154733/74855235}
    def ordered(i,j):
        p,q = (1 if k<4 else .5 for k in (i,j))
        distance = dist(pts[i],pts[j])
        radius = distance*dilation
        if radius<=p+q:
            raise ValueError("closed balls must be disjoint")
        t = (pts[i][2]-pts[j][2])/distance
        leg = [1,t]
        for n in range(2,13):
            leg.append(((2*n-1)*t*leg[-1]-(n-1)*leg[-2])/n)
        return word[i]*word[j]*fsum(s[l]*r[m]*p**l*q**(m-2)*factorial(l+m)*
                                     leg[l+m]/radius**(l+m+1) for l in s for m in r)
    return fsum(ordered(i,j) for i,j in product(range(8),repeat=2) if i!=j)


class DirectResponse(unittest.TestCase):
    def test_fixed_spacing_diagnostic(self):
        for h,L,target in [(4,1,'DD0'),(.6,1,'DD0'),(.6,1.5,'AA1')]:
            scores = {}
            for x,y,k in product((A,D),(A,D),range(4)):
                word = x+rotate(y,k)
                name = classes()[coefficients(word)]
                value = direct_score(word,h,L)
                self.assertAlmostEqual(value,scores.setdefault(name,value),places=10)
            self.assertEqual(max(scores,key=scores.get),target)
        with self.assertRaises(ValueError):
            direct_score(A+A,0)


if __name__ == '__main__':
    print(certify())
    unittest.main()
