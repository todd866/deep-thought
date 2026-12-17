"""Hidden cells recovered from consecutive visible readings, in floating point."""
import unittest
from math import hypot,sqrt,pi
from models.square_harmonics import pair
from random import Random

from models.square_bath import activation,chart,gate,scale,tick
from models.square_decode import (RATE,advance,decode,decode_trace,
                                  displacement,prechart,reverse,stitch)

ZERO = (0.,)*5
PHASE = activation((0.,.7,1.9,2.6,3.))


def kinked(x):
    """Non-smooth response attaining the Lipschitz bound 1/2."""
    return tuple(abs(v)/2 for v in x)


RESPONSES = PHASE,kinked


def vector(rng,size=1.):
    return tuple(size*rng.gauss(0,1) for _ in ZERO)


def spread(rng):
    return vector(rng,10**rng.uniform(-3,3))


def gap(u,v):
    return hypot(*(a-b for a,b in zip(u,v,strict=True)))


class SquareDecode(unittest.TestCase):
    def near(self,u,v,size):
        self.assertLessEqual(gap(u,v),1e-9*size)

    def replays(self,x,z,response):
        """The decoded cells must drive the gate from x to z."""
        y,w = decode(x,z,response)
        size = hypot(*x,*z)
        out,emitted = gate(x,y,response)
        self.near(out,z,size)
        self.near(emitted,w,size)
        self.assertAlmostEqual(hypot(*x,*y),hypot(*z,*w),delta=1e-9*size)
        return y,w

    def test_known_hidden_cells(self):
        rng = Random(42)
        for response in RESPONSES:
            for big,small in (1.,1.),(1e3,1e-3),(1e-4,1e2),(1.,1e-7):
                x,y = vector(rng,big),vector(rng,small)
                z,w = gate(x,y,response)
                size = hypot(*x,*y)
                for found,cell in zip(decode(x,z,response),(y,w)):
                    self.near(found,cell,size)
                before = chart(x,y,response,True)
                for found,cell in zip(prechart(x,z,response),before):
                    self.near(found,cell,size)

    def test_arbitrary_traces(self):
        rng = Random(7)
        for response in RESPONSES:
            trace = [spread(rng) for _ in range(12)]
            for x,z in zip(trace,trace[1:]):
                self.replays(x,z,response)

    def test_zero_and_quiet_readings(self):
        rng = Random(3)
        for response in RESPONSES:
            self.assertEqual(decode(ZERO,ZERO,response),(ZERO,ZERO))
            x = vector(rng)
            norm,image = hypot(*x),response(x)
            y,w = self.replays(x,image,response)
            self.near(y,ZERO,norm)
            self.near(w,scale(sqrt(norm**2-hypot(*image)**2)/norm,x),norm)
            self.replays(ZERO,x,response)
            self.replays(x,ZERO,response)

    def test_reversal_swaps_the_cells(self):
        rng = Random(11)
        for response in RESPONSES:
            x,z = vector(rng),vector(rng,3.)
            y,w = decode(x,z,response)
            for found,cell in zip(decode(z,x,response),(w,y)):
                self.near(found,cell,hypot(*x,*z))

    def test_ring_cells_are_recovered(self):
        rng = Random(5)
        for response in RESPONSES:
            state = vector(rng),tuple(vector(rng,.3) for _ in range(3))
            size = hypot(*state[0],*(v for cell in state[1] for v in cell))
            visible,consumed,emitted = [state[0]],[],[]
            for _ in range(10):
                consumed.append(state[1][0])
                state = tick(state,response)
                emitted.append(state[1][-1])
                visible.append(state[0])
            hidden = decode_trace(visible,response)
            for (y,w),cell,out in zip(hidden,consumed,emitted,strict=True):
                self.near(y,cell,size)
                self.near(w,out,size)

    def test_stitched_state_replays_both_ways(self):
        rng = Random(9)
        for response in RESPONSES:
            trace = [vector(rng) for _ in range(9)]
            size = hypot(*(v for x in trace for v in x))
            state = stitch(trace,4,response)
            self.assertEqual((len(state[1]),len(state[2])),(4,4))
            for start,rest in (state,trace[5:]),(reverse(state),trace[3::-1]):
                for x in rest:
                    start = advance(start,response)
                    self.near(start[0],x,size)

    def test_displacement_is_a_contraction(self):
        rng = Random(1)
        for response in RESPONSES:
            points = [(spread(rng),spread(rng)) for _ in range(30)]
            points += [(ZERO,vector(rng)),(vector(rng),ZERO),(ZERO,ZERO)]
            moved = [displacement(a,b,response) for a,b in points]
            for (a,b),(da,db) in zip(points,moved):
                for (c,d),(dc,dd) in zip(points,moved):
                    self.assertLessEqual(
                        hypot(gap(da,dc),gap(db,dd)),
                        RATE*hypot(gap(a,c),gap(b,d))*(1+1e-9))

    def test_identical_complete_histories(self):
        def folded(x):
            t = abs(x[0])
            return (-min(t/2,max(0.,(t-sqrt(2))/(sqrt(2)-1))),)
        self.assertEqual(folded((1.,)),(0.,))
        self.assertEqual(folded((0.,)),(0.,))
        for i in range(11):
            u = 1+i/100
            y = (sqrt(2*u*u-1),)
            state = ((1.,),(y,),())
            after = advance(state,folded)
            self.near(after[0],(1.,),1.)
            self.near(after[2][0],y,1.)
            self.near(advance(after,folded)[0],(0.,),1.)
            self.near(advance(reverse(state),folded)[0],(0.,),1.)

    def test_hidden_balls(self):
        rng = Random(19)
        for n in (2, 5, 64, 512):
            e = (1.,)+(0.,)*(n-1)
            def projected(t):
                raw = tuple((sqrt(2)*a-b)/(sqrt(2)-1)
                            for a,b in zip(e,t,strict=True))
                norm = hypot(*raw)
                return scale(min(1.,hypot(*t)/(2*norm)),raw) if norm else raw

            for radius in (0., .03, .1):
                direction = tuple(rng.gauss(0,1) for _ in e)
                delta = scale(radius/hypot(*direction),direction)
                v = tuple(a+b for a,b in zip(e,delta,strict=True))
                length = hypot(*v)
                y = scale(sqrt(2*length**2-1)/length,v)
                recovered = scale(hypot(1.,*y)/(sqrt(2)*hypot(*y)),y)
                self.near(recovered,v,1.)
                start = (e,(y,),())
                after = advance(start,projected)
                self.near(after[0],e,1.)
                self.near(after[2][0],y,1.)
                past, future, expected = reverse(start), after, e
                for _ in range(12):
                    expected = projected(expected)
                    past = advance(past,projected)
                    future = advance(future,projected)
                    self.near(past[0],expected,1.)
                    self.near(future[0],expected,1.)

    def test_equal_energy_score_histories(self):
        q = tuple(i*pi/5 for i in range(5))
        response = activation(q)
        def score(x):
            points = [a+b for a,b in zip(q,x,strict=True)]
            return sum(pair(a-b) for i,a in enumerate(points)
                       for b in points[:i])/10
        states = []
        for mask in range(16):
            trace = [ZERO,ZERO]
            for k in range(5):
                v = (1.,-1.,0.,0.,0.)
                if k and mask & (1 << (k-1)):
                    v = scale(-1.,v[::-1])
                trace.extend((scale(.05/(k+1),v),ZERO))
            state = stitch(trace,0,response)
            flat = tuple(a for cell in state[1] for a in cell)
            for other in states:
                self.assertAlmostEqual(hypot(*flat),hypot(*other),places=12)
                self.assertGreater(gap(flat,other),.001)
            states.append(flat)
            if not mask:
                scores = list(map(score,trace))
            for expected,value in zip(trace,scores,strict=True):
                self.near(state[0],expected,1.)
                self.assertAlmostEqual(score(state[0]),value,places=13)
                state = advance(state,response)

    def test_rejects_weak_contraction(self):
        rng = Random(2)
        with self.assertRaises(ValueError):
            decode(vector(rng),vector(rng),lambda v:scale(.9,v))


if __name__=="__main__":
    unittest.main()
