"""Finite checks of the coupled experiment and the batch allocation tradeoff."""
from itertools import combinations
from math import comb, pi
from random import Random
import unittest
from models.square_batch import batched
from models.square_harmonics import pair


class RandomBatch(unittest.TestCase):
    def test_exact_incidence(self):
        for n in range(3,10):
            for k in range(2,n+1):
                hits = trials = 0
                for group in combinations(range(n),k):
                    for special in combinations(group,2):
                        trials += 1
                        hits += 0 in group and 1 in group and (0 in special or 1 in special)
                self.assertEqual(hits*comb(n,2),trials*(2*k-3))

    def test_shared_tape(self):
        n,k = 7,4
        edges = list(combinations(range(n),2))
        t = 1e-4
        for seed in range(5):
            rng = Random(seed)
            first = rng.sample(edges,seed)
            priority = {e:rng.random() for e in edges}
            def second(view):
                count = sum(round(20*f) for f in view)%6
                return sorted(edges,key=priority.get)[:count]
            total = leaks = hits = baseline_cost = 0
            for group in combinations(range(n),k):
                base = [pi/2 if i in group else 0. for i in range(n)]
                def table(x):
                    return {(i,j):pair(x[i]-x[j]) if (i in group)==(j in group)
                            else pair(pi/2) for i,j in edges}
                baseline = table(base)
                batch = second([baseline[e] for e in first])
                baseline_cost += len(batch)
                for i,j in combinations(group,2):
                    total += 1
                    leak = any(a in group and b in group and
                               (i in (a,b) or j in (a,b)) for a,b in first)
                    hit = (i,j) in batch
                    leaks += leak
                    hits += hit
                    transcripts = []
                    for sign in (1,-1):
                        x = base.copy()
                        x[i] += t
                        x[j] += sign*t
                        answers = table(x)
                        for e in edges:
                            self.assertLessEqual(abs(answers[e]-pair(x[e[0]]-x[e[1]])),t*t)
                        view = [answers[e] for e in first]
                        transcripts.append(view+[answers[e] for e in second(view)])
                    if not leak and not hit:
                        for a,b in zip(*transcripts,strict=True):
                            self.assertAlmostEqual(a,b,places=14)
            self.assertLessEqual(leaks*comb(n,2),total*len(first)*(2*k-3))
            self.assertLessEqual(hits,baseline_cost)

    def test_budget_split(self):
        n = 49
        for width in (1,2,4,7,16,n):
            x = [(i%2)*pi/2+i*.001 for i in range(n)]
            calls = []
            def oracle(edges):
                calls.append(len(edges))
                return {(i,j):pair(x[i]-x[j])+(-1)**i*1e-8 for i,j in edges}
            read = batched(n,oracle,1e-8,block_width=width)
            self.assertLessEqual(calls[0],n+n*(width-1)//2)
            self.assertLessEqual(sum(calls[1:]),n+4*((n+width-1)//width)**2)
            for i,j in combinations(range(n),2):
                self.assertLessEqual(abs(read(i,j)-pair(x[i]-x[j])),140e-8)
