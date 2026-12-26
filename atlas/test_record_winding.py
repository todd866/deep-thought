from itertools import combinations
import unittest
from atlas.record_winding import CYCLE, all_paths, step, vertex, witness


class RecordWinding(unittest.TestCase):
    def test_static_projections(self):
        for k in range(1,5):
            rows = {x for x in range(1<<(3*k)) if vertex(x,k) in CYCLE}
            for i in range(3*k):
                self.assertEqual(len({x | (1<<i) for x in rows}),1<<(3*k-1))
        self.assertNotIn(12,all_paths(2))
        self.assertIn(vertex(12,2),CYCLE)

    def test_diamonds(self):
        for k in range(2,5):
            grid = {x:vertex(x,k) for x in range(1<<(3*k)) if vertex(x,k) in CYCLE}
            checked = 0
            for x,u in grid.items():
                for i,j in combinations(range(3*k),2):
                    a,b = x^(1<<i),x^(1<<j)
                    y = a^(1<<j)
                    if {a,b,y} <= grid.keys():
                        checked += 1
                        self.assertEqual(step(u,grid[a])+step(grid[a],grid[y]),
                                         step(u,grid[b])+step(grid[b],grid[y]))
            self.assertGreater(checked,0)

    def test_witnesses(self):
        for k in [1,2,3,4,10,31,100]:
            seen = set()
            for j in range(k+1):
                x = d = s = 0
                path = witness(k,j)
                self.assertEqual(sorted(path),list(range(3*k)))
                for i in path:
                    y = x | (1<<i)
                    u,v = vertex(x,k),vertex(y,k)
                    d += step(u,v)
                    s += int((u,v)==(4,0))-int((u,v)==(0,4))
                    x = y
                self.assertEqual(d,6*j-3*k)
                self.assertEqual(d,6*s+CYCLE.index(vertex(x,k)))
                seen.add(s%(k+1))
            self.assertEqual(len(seen),k+1)

    def test_exhaustive(self):
        for k in range(1,6):
            paths = all_paths(k)
            terminal = paths[(1<<(3*k))-1]
            self.assertEqual(sorted(terminal),list(range(-3*k,3*k+1,6)))
            for row in paths.values():
                self.assertEqual(len(row),len({d%(6*(k+1)) for d in row}))
