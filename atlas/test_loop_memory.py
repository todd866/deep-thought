import unittest
from itertools import permutations, product, combinations
from atlas.loop_memory import potential, update, ranks, positive
from atlas.record_winding import vertex,CYCLE


class LoopMemory(unittest.TestCase):
    def test_all_positive(self):
        for k in range(1,5):
            for p in product(permutations(range(k)),repeat=3):
                self.assertEqual(positive(p),((1<<(3*k))-1,p))

    def test_involutions(self):
        for k in range(1,6):
            for x,j,p in product(range(1<<k),range(k+1),permutations(range(k))):
                other = (1<<j)-1
                self.assertEqual(potential(x,other,potential(x,other,p)),p)

    def test_squares(self):
        k = 2
        grid = {x for x in range(64) if vertex(x,k) in CYCLE}
        for x in grid:
            for i,j in combinations(range(6),2):
                a,b = x^(1<<i),x^(1<<j)
                if not {a,b,a^(1<<j)} <= grid:
                    continue
                self.assertEqual(i//k,j//k)
                for p in product(permutations(range(k)),repeat=3):
                    self.assertEqual(update(a,i,update(x,i,p)),p)
                    self.assertEqual(update(a,j,update(x,i,p)),update(b,i,update(x,j,p)))

    def test_cube_graph(self):
        for k in range(1,5):
            cubes = {}
            edges = 0
            for x in range(1<<(3*k)):
                if vertex(x,k) not in CYCLE:
                    continue
                incident = [(b,x & ~(((1<<k)-1)<<(b*k))) for b in range(3)
                            if vertex(x^(1<<(b*k)),k) in CYCLE]
                self.assertEqual(len(incident),2)
                a,b = incident
                cubes.setdefault(a,set()).add(b)
                cubes.setdefault(b,set()).add(a)
                edges += 1
            seen = set()
            todo = [next(iter(cubes))]
            while todo:
                v = todo.pop()
                if v not in seen:
                    seen.add(v)
                    todo.extend(cubes[v]-seen)
            self.assertEqual(len(seen),len(cubes))
            self.assertEqual(sum(map(len,cubes.values())),2*edges)
            self.assertEqual(edges-len(cubes)+1,ranks(k)[0])
        self.assertEqual(ranks(5),(23041,1728000))

    def test_five_each_bank(self):
        ident = tuple(range(5))
        for b in range(3):
            for p in permutations(ident):
                program = tuple(p if i==b else ident for i in range(3))
                self.assertEqual(positive(program),(32767,program))
