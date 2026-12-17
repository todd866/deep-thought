from random import Random
import unittest

from models.observer_projection import experiment, project


def fixtures():
    rng = Random(23)
    yield "boundary", [(-.25)**j for j in range(36)], lambda i,t,h,v: 1 if v>=h else -1
    yield "zero", [], lambda i,t,h,v: -1
    yield "mixed", [rng.uniform(-1,1)*.25**j for j in range(40)], lambda i,t,h,v: (-1)**i
    yield "alternating", [0.,0.]+[(-1)**j*1.5*.25**12/11 for j in range(2,13)], lambda i,t,h,v: 1


class Projection(unittest.TestCase):
    def test_end_to_end(self):
        for name,c,shift in fixtures():
            with self.subTest(name=name):
                stats = experiment(c,shift)
                self.assertEqual(stats["queries"],240220)
                self.assertLessEqual(stats["residual_units"],4)
                self.assertLessEqual(stats["error_units"],1)

    def test_inconsistent(self):
        with self.assertRaises(ArithmeticError):
            project([((1.,),0.),((1.,),1.)],(0.,),.01,max_passes=4)


if __name__ == "__main__":
    for name,c,shift in fixtures():
        print(name,experiment(c,shift))
