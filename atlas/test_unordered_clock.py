import unittest
from itertools import product, permutations, combinations
from atlas.unordered_clock import recover, collision


def dist(x,y):
    return (x^y).bit_count()


class UnorderedClock(unittest.TestCase):
    def test_all_single_errors(self):
        # Cube coordinate permutations and flips reduce every minimal triple to this one.
        for flip in product([0]+[1<<j for j in range(10)],repeat=3):
            rows = [a^b for a,b in zip((0,31,1023),flip)]
            for order in permutations(range(3)):
                got = [order[i] for i in recover([rows[j] for j in order])]
                self.assertIn(got,([0,1,2],[2,1,0]))

    def test_collision(self):
        for e in range(1,40):
            first,second,obs = collision(e)
            for truth,(i,j,k) in [(first,(0,1,2)),(second,(1,0,2))]:
                self.assertEqual([dist(x,y) for x,y in zip(truth,obs)],[e]*3)
                self.assertEqual([dist(truth[x],truth[y]) for x,y in [(i,j),(j,k),(i,k)]],
                                 [4*e,4*e,8*e])
            self.assertEqual([dist(x,y) for x,y in combinations(obs,2)],[4*e,6*e,6*e])

    def test_polarity(self):
        for flip in product([0]+[1<<j for j in range(6)],repeat=3):
            self.assertEqual(recover([x^y for x,y in zip((56,63,0),flip)],blank=63),[1,0,2])
        for a,b in [(1,2),(2,1)]:
            self.assertEqual([dist(x,y) for x,y in zip((a,b,15),(0,3,15))],[1,1,0])

    def test_long(self):
        rows = [(1<<(i*7))-1 for i in range(17)]
        order = [(i*5)%17 for i in range(17)]
        self.assertIn([order[i] for i in recover([rows[j]^(1<<j) for j in order])],
                      [list(range(17)),list(reversed(range(17)))])

    def test_noiseless_recognition(self):
        from atlas.unordered_clock import exact_history
        def once(order):
            steps = [x^y for x,y in zip(order,order[1:])]
            return all(not (x&y) for x,y in combinations(steps,2))
        for n in range(1,6):
            for rows in combinations(range(8),n):
                actual = exact_history(rows)
                self.assertEqual(actual is not None, any(once(order) for order in permutations(rows)))
                if actual is not None:
                    self.assertTrue(once([rows[i] for i in actual]))
        self.assertIsNone(exact_history([0,1,2,3]))
        self.assertTrue(all(exact_history(t) for t in combinations(range(4),3)))
