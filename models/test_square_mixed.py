"""Direct target traces and scaled joint projectors, using exact dyadic inputs."""
import unittest
from itertools import product

if __package__:
    from . import square_record as game
else:
    import square_record as game


def state(x, y, z):
    return (((1+z)/2, (x-1j*y)/2), ((x+1j*y)/2, (1-z)/2))


H = ((1, 1), (1, -1))
S_DAG = ((1, 0), (0, -1j))


def rotate(rho, u):
    norm2 = sum(abs(a)**2 for a in u[0])
    return tuple(tuple(sum(u[i][k]*rho[k][l]*u[j][l].conjugate()
                           for k, l in product(range(2), repeat=2))/norm2
                       for j in range(2)) for i in range(2))


def replies(rho, writes=1):
    flip = [(a//2)*(writes % 2) for a in game.BASIS]
    reduced = {(a, b): sum(rho[i ^ flip[a]][i ^ flip[b]] for i in range(2))
               for a, b in product(game.BASIS, repeat=2)}
    return {(i, j, s, t): sum(p[a][b]*q[a][b]*v for (a, b), v in reduced.items())/64
            for i, j in product(game.QUESTIONS, repeat=2)
            for s, p in game.ROWS[i].items() for t, q in game.COLS[j].items()}


def wins(law):
    return sum(v for (i, j, s, t), v in law.items() if s[j] == t[i])


class MixedTarget(unittest.TestCase):
    def test_copy_and_no_copy(self):
        blank, mixed = state(0, 0, 1), state(0, 0, 0)
        for writes, score in [(1, 7), (2, 9)]:
            law = replies(blank, writes)
            self.assertEqual(law, replies(mixed, writes))
            self.assertEqual(sum(law.values()), 9)
            self.assertEqual(wins(law), score)
        self.assertEqual(wins(replies(rotate(blank, H))), 9)
        self.assertEqual(wins(replies(rotate(mixed, H))), 7)

    def test_three_axes(self):
        for x, y, z in product([-1, -.5, 0, .5, 1], repeat=3):
            if x*x+y*y+z*z > 1:
                continue
            rho = state(x, y, z)
            scores = [wins(replies(r)) for r in (rho, rotate(rho, S_DAG), rotate(rho, H))]
            self.assertEqual(scores, [7+2*v for v in (x, y, z)])
            delta = [[rho[i][j]-rho[1-i][1-j] for j in range(2)] for i in range(2)]
            d2 = delta[0][1]*delta[1][0]-delta[0][0]*delta[1][1]
            self.assertEqual(sum((v-7)**2 for v in scores[1:]), 4*d2)
