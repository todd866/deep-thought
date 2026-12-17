"""Direct edge optimization for cue-dependent frames and a loop check."""
from math import acos,cos,hypot,pi,sin,sqrt
from random import Random
from unittest import TestCase

from models.square_cue import PLANAR,IDEAL


def combine(a,b,x=1,y=1):
    return tuple(x*p+y*q for p,q in zip(a,b))


def unit(a):
    return tuple(p/hypot(*a) for p in a)


def angle(a,b):
    return acos(max(-1,min(1,sum(x*y for x,y in zip(unit(a),unit(b))))))


def frame(a,b,c,t,r):
    u = (cos(a)*cos(b),sin(a)*cos(b),sin(b))
    w = (-sin(a)*cos(c)-sin(b)*cos(a)*sin(c),
         cos(a)*cos(c)-sin(b)*sin(a)*sin(c), cos(b)*sin(c))
    leaves = [combine(u,w,cos(h),sin(h)) for h in (t,r)]
    rounded = [tuple(x if sin(h)>=0 else -x for x in w) for h in (t,r)]
    return u,leaves,rounded


class TurnTest(TestCase):
    def check_loop(self,frames):
        loop = total = misalignment = 0
        for i in range(3):
            u,v,w = frames[i]
            a,b,c = frames[(i+1)%3]
            left,right = u+v[0],b[1]+a
            adj1,adj2 = u+w[0],c[1]+a
            d = angle(adj1,adj2)
            loop += d
            def dot(x,y):
                return sum(i*j for i,j in zip(x,y))
            det = dot(u,c[1])*dot(w[0],a)-dot(u,a)*dot(w[0],c[1])
            error = 1-abs(det)
            misalignment += error/3
            p,q = combine(u,b[1]),combine(v[0],a)
            plus,minus = combine(p,q),combine(p,q,1,-1)
            f = (hypot(*plus)+hypot(*minus))/(4*sqrt(2))
            total += f/3
            cap = max(((1+1/sqrt(2))/2)**2, ((1+cos(d/2))/2)**2-error/16)
            self.assertLessEqual(f*f,cap+1e-12)
            x,y = unit(plus),unit(minus)
            target = combine(x,y)+combine(x,y,1,-1)
            for prev,new in ((left,adj1),(right,adj2)):
                alpha = angle(prev,target)
                if alpha <= pi/8:
                    self.assertLessEqual(angle(new,target),2*alpha+1e-10)
        self.assertGreaterEqual(loop,pi/2-1e-10)
        score = .5+sqrt(2)*total/4
        self.assertLessEqual(score,(IDEAL+PLANAR)/2-sqrt(2)*misalignment/128+1e-12)
        return score

    def test_independent_rotations(self):
        rng = Random(310)
        for _ in range(300):
            self.check_loop([frame(*(rng.uniform(-pi,pi) for _ in range(5))) for _ in range(3)])

    def test_trine_and_perturbations(self):
        rng = Random(42)
        base = [(i*2*pi/3,0,0,7*pi/12,-7*pi/12) for i in range(3)]
        self.assertAlmostEqual(self.check_loop([frame(*row) for row in base]),(PLANAR+IDEAL)/2)
        for _ in range(300):
            self.check_loop([frame(*(x+rng.uniform(-.08,.08) for x in row)) for row in base])

    def test_tilts_from_common_to_orthogonal(self):
        # Rotate the third frame around its center, keeping all leaf offsets.
        for k in range(181):
            self.check_loop([frame(i*2*pi/3,0,k*pi/180 if i==2 else 0,7*pi/12,-7*pi/12)
                             for i in range(3)])

    def test_interpolation(self):
        # Signed leaf angles, including both near-parallel limits.
        for j in range(1,24):
            for k in range(1,24):
                a,b = j*pi/48-pi/4,k*pi/48-pi/4
                m,h,l = sin(a+b),cos(a+b),cos(a-b)
                weight = m/(1+h)
                for angle1 in (0,pi/3,pi,1.7):
                    for angle2 in (0,pi/6,pi,2.2):
                        for mass in (0,.25,.75,1):
                            c = mass*cos(angle1+a+b)
                            d = (1-mass)*cos(angle2+a-b)
                            z = mass*cos(angle1)
                            x = 1-m*l+(l-m)*(c+d)
                            y = 1+m*l+(l+m)*(c-d)
                            f2 = (sqrt(max(0,x))+sqrt(max(0,y)))**2/8
                            def upper(t):
                                return (1+h)/(4*h)*(1-weight*m*t+(t-weight*m)*c+(weight*t-m)*d)
                            self.assertLessEqual(f2,upper(l)+1e-12)
                            self.assertLessEqual(upper(abs(m)),((1+1/sqrt(2))/2)**2+1e-12)
                            self.assertLessEqual(upper(1),(1+sqrt((1+z)/2))**2/4-(1-mass)/8+1e-12)
