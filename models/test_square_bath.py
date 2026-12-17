from math import dist,hypot,pi
from random import Random
from unittest import TestCase

from models.square_bath import activation,gate,tick,reflect
from models.square_splay import step


class BathTest(TestCase):
    def test_gate(self):
        rng = Random(7)
        for n in (2,4,7):
            f = activation([i*pi/n for i in range(n)])
            for _ in range(80):
                x,y = [tuple(rng.uniform(-1,1) for _ in range(n)) for _ in range(2)]
                a,b = gate(x,y,f)
                self.assertAlmostEqual(hypot(*x,*y),hypot(*a,*b))
                u,v = gate(a,b,f)
                self.assertLess(dist(x,u)+dist(y,v),1e-11)
                self.assertLessEqual(hypot(*a),.5*hypot(*x)+1.5*hypot(*y)+1e-12)

    def test_echo(self):
        n = 5
        lock = tuple(pi*i/n for i in range(n))
        f = activation(lock)
        x = (.2,-.1,0.,.1,-.2)
        zero = (0.,)*n
        for size in (1,2,4,8,16):
            state = x,(zero,)*size
            angles = [a+b for a,b in zip(x,lock)]
            for _ in range(size):
                state = tick(state,f)
                angles = step(angles,zero)
                self.assertLess(dist(state[0],[a-b for a,b in zip(angles,lock)]),1e-13)
            state = tick(state,f)
            self.assertGreater(hypot(*state[0]),.51*hypot(*x))

    def test_reverse(self):
        f = activation([0.,1.,2.])
        state = (.2,-.1,-.1),((.5,-.5,0.),(.1,.3,-.4),(-.2,0.,.2))
        u = state
        for _ in range(12):
            u = tick(u,f)
        u = reflect(u)
        for _ in range(12):
            u = tick(u,f)
        x,ring = reflect(u)
        self.assertLess(dist(state[0],x),1e-10)
        self.assertLess(max(map(dist,state[1],ring)),1e-10)

    def test_threshold_and_total(self):
        f = activation([0.,pi/3,2*pi/3])
        for n in (1,7,37,401):
            for d in ((1.,-1.,0.),(1.,1.,-2.)):
                v = tuple(x/(hypot(*d)*n**.5) for x in d)
                zero = (0.,)*3
                x = zero
                total = emitted = 0.
                for t in range(n+50):
                    y = v if t<n else zero
                    z,out = gate(x,y,f)
                    r = hypot(*x,*y)
                    self.assertLessEqual((3-2**.5)*r,2*hypot(*x,*z)+1e-11)
                    self.assertLessEqual(hypot(*z),3/n**.5+1e-11)
                    total += hypot(*z)**2
                    emitted += hypot(*out)**2
                    x = z
                self.assertAlmostEqual(emitted+hypot(*x)**2,1)
                self.assertGreaterEqual(total,1/(8/(3-2**.5)**2-1)-1e-10)
                self.assertLessEqual(total,9+1e-10)

    def test_small_signal(self):
        from models.square_bath import force_change
        from models.square_splay import force
        for t in (-4.,-.1,0.,.53,pi,4.):
            for d in (-5.,-.4,.3,6.):
                self.assertAlmostEqual(force_change(t,d),force(t+d)-force(t))
        f = activation([0.,pi/3,2*pi/3])
        x = (1e-30,-1e-30,0.)
        self.assertGreater(hypot(*f(x)),hypot(*x)/4)
        self.assertLessEqual(hypot(*f(x)),hypot(*x)/2)
