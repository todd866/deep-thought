import unittest
from itertools import combinations
from math import pi
from random import Random
from models.square_harmonics import pair
from models.square_one_batch import decode, repetitions


class CompleteBatch(unittest.TestCase):
    def test_precollected(self):
        rng = Random(33)
        for n in (3,29,181):
            for pattern in ("uniform","binary","sparse","bridge"):
                x = [0.]
                for i in range(1,n):
                    if pattern=="uniform":
                        x.append(i*pi/n)
                    elif pattern=="binary":
                        x.append((i%2)*pi/2)
                    elif pattern=="sparse":
                        x.append(pi/2+(.024 if i==1 else -.04 if i==2 else 0))
                    else:
                        x.append(rng.choice((.22,-.24,.49,-.46))*pi+rng.random()*.01)
                edges = list(combinations(range(n),2))
                truth = {(i,j):pair(x[i]-x[j]) for i,j in edges}
                eta = 1e-8
                def table():
                    return {e:f+rng.choice((-eta,eta)) for e,f in truth.items()}
                reference = {e:f for e,f in table().items() if e[0]==0}
                distances,signs,bridge = table(),table(),table()
                if pattern=="sparse" and n==181:
                    for i in range(1,n-1,2):
                        distances[i,i+1] = pair(pi/3)
                estimate = decode(n,reference,distances,signs,bridge,eta,rng)
                self.assertLess(max(abs(estimate(*e)-f) for e,f in truth.items()),.001)

    def test_counts(self):
        a,b = repetitions(12,.002)
        c,d = repetitions(120,.002)
        self.assertGreater(c,a)
        self.assertEqual(b,d)
