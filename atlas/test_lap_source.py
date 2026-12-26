"""Count distinct future bit streams and run the autonomous product in both directions."""
import unittest
from itertools import product
from atlas.test_lap_program import gates, tick


def bits(code,w):
    return ''.join('0'*a+'1'*w+'0'*(w-a) for a in code)


def rotate(s,k):
    return s[k:]+s[:k]


class LapSource(unittest.TestCase):
    def test_exact_periodic_count(self):
        for w in range(1,6):
            for n in range(1,6):
                states = set()
                normalized = []
                for code in product(range(w),repeat=n):
                    s = bits(code,w)
                    states.update(rotate(s,k) for k in range(len(s)))
                    if min(code) == 0:
                        normalized.extend(rotate(s,k) for k in range(2*w))
                self.assertEqual(len(normalized),len(set(normalized)))
                self.assertEqual(set(normalized),states)
                self.assertEqual(len(states),2*w*(w**n-(w-1)**n))

    def test_return_and_inverse(self):
        labels = 4
        g = gates(7)
        for code in product(range(3), repeat=4):
            s = bits(code,3)
            for x in range(7):
                register = x
                state = (0,x)
                history = []
                for a in code:
                    for _ in range(6):
                        history.append((s,state))
                        state = tick(state,s[0]=='1',labels,g)
                        s = rotate(s,1)
                    register = g[a](register)
                    self.assertEqual(state[1],register)
                self.assertEqual((s,state),(bits(code,3),(0,register)))
                for expected in reversed(history):
                    s = rotate(s,-1)
                    phase,b = state
                    if s[0]=='1':
                        state = phase,g[phase%3](b)
                    else:
                        state = (phase-1)%(labels*3),b
                    self.assertEqual((s,state),expected)


if __name__ == '__main__':
    unittest.main()
