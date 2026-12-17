from itertools import combinations
from math import pi
from random import Random
import unittest
from models.square_two_batch import design, select, decode
from models.square_harmonics import pair


class TwoBatch(unittest.TestCase):
    def test_design(self):
        eta,high,low,columns = design(64,.002,Random(12))
        self.assertGreater(high,0)
        self.assertGreater(low,0)
        self.assertGreater(len(columns),16000)
        self.assertLess(len(set(columns)),len(columns))

    def test_schedules(self):
        rng = Random(714)
        n = 64
        eta = 1e-7
        for k in (0,2,15,17,45,63,-1):
            x = [0.] + [pi/2 if i<=k else .002*i/n for i in range(1,n)]
            if k>1:
                x[1] += .043
                x[2] -= .029
            if k<0:
                x = [rng.random()*pi for i in x]
            def noisy(i,j):
                return pair(x[i]-x[j])+rng.choice((-eta,eta))
            ref = {(0,i):noisy(0,i) for i in range(1,n)}
            columns = [(j,[noisy(i,j) for i in range(n)]) for j in range(n)]
            plan = select(n,ref,columns,rng)
            self.assertLessEqual(len(plan.sign_edges()),n**(4/3)+n)
            self.assertLessEqual(len(plan.precise_edges(n)),2*n)
            high = {e:noisy(*e) for e in plan.precise_edges(n)}
            low = {e:noisy(*e) for e in plan.sign_edges()}
            read = decode(n,eta,ref,plan,high,low)
            for i,j in combinations(range(n),2):
                self.assertLessEqual(abs(read(i,j)-pair(x[i]-x[j])),10000*eta)

    def test_asymptotic_allocations(self):
        from models.square_two_batch import allocation
        self.assertEqual(allocation(1000,.005).screening,0)
        n = 10**18
        budget = allocation(n,.005)
        self.assertGreater(budget.screening,0)
        self.assertGreaterEqual(budget.sign_budget/n,40000)
        self.assertLess(budget.small_limit,n)
        self.assertGreater(budget.refinement,0)

    def test_scaled_perpendicular_branch(self):
        # Exercise the asymptotic route without allocating a trillion lines.
        from dataclasses import replace
        from models.square_two_batch import allocation
        n = 25
        rng = Random(22)
        budget = replace(allocation(n,.005),small_limit=24,sign_budget=100)
        eta = budget.eta
        x = [0.]+[pi/2+t for t in (.09,-.08,.04,-.03,.02,-.01)]+[pi/2]*18
        def means(edges,eps):
            return {(i,j):pair(x[i]-x[j])+rng.choice((-eps,eps)) for i,j in edges}
        ref = means([(0,i) for i in range(1,n)],eta)
        screen = means(ref,eta**2)
        plan = select(n,ref,(),rng,budget=budget,screen=screen)
        self.assertEqual(set(plan.anchors),set(range(1,6)))
        self.assertEqual(len(plan.refinement_edges()),24)
        query = decode(n,eta,ref,plan,means(plan.precise_edges(n),eta),
                       means(plan.sign_edges(),eta),refined=means(plan.refinement_edges(),eta**2))
        for i,j in combinations(range(n),2):
            self.assertLessEqual(abs(query(i,j)-pair(x[i]-x[j])),10000*eta)
