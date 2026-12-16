"""Numerical controls for the exact reversible-pointer results."""
import cmath
import math
import unittest


def circle_write(z, m, t):
    # Evaluate the schedule from its three interpolation conditions.
    angle = (2*z.real - z.imag/2)*t + (z.imag/2 - z.real)*t*t
    return m * cmath.rect(1, angle)


def records(phases, m):
    result = [m]
    for z in phases:
        result.extend([circle_write(z, m, 1), circle_write(z, m, 2)])
        m = result[-1]
    return result


def spatial(z, pointer, t):
    # Independent Rodrigues rotation about the horizontal tangent.
    a, b = -z.imag, z.real
    x, y, h = pointer
    c, s = math.cos(t), math.sin(t)
    dot = a*x + b*y
    return (c*x + s*b*h + (1-c)*a*dot,
            c*y - s*a*h + (1-c)*b*dot,
            c*h + s*(a*y-b*x))


def point(radius, x, upper):
    y = math.sqrt(max(0.0, (radius-x)*(radius+x)))
    return complex(x, y if upper else -y)


def chord_centre(radius, t, error, upper):
    return (point(radius, max(-radius, t-error), upper)
            + point(radius, min(radius, t+error), upper))/2


class PointerTests(unittest.TestCase):
    def test_one_final_direction_collides(self):
        # At time 2 the y coordinate alone survives. At time 1 they separate.
        m = cmath.rect(1, 2.9)
        self.assertEqual(circle_write(1, m, 2), circle_write(-1, m, 2))
        self.assertGreater(abs(circle_write(1, m, 1) - circle_write(-1, m, 1)), 1.6)

    def test_unknown_blank_two_readings_collide(self):
        # The two antipodes x=y give identical readings at both times after
        # an appropriate change of the initially unobserved pointer.
        z = complex(1, 1)/math.sqrt(2)
        m = cmath.rect(1, -2.9)
        a, b = records([z], m), records([-z], m*cmath.rect(1, 2*z.real))
        self.assertGreater(abs(a[0]-b[0]), 1)
        for i in (1, 2):
            self.assertAlmostEqual(abs(a[i]-b[i]), 0)

    def test_register_reuse_and_unseen_tail(self):
        phases = [cmath.rect(1, 0.37*i) for i in range(64)]
        for m in (1, -1, 1j, cmath.rect(1, -3.12)):
            values = records(phases, m)
            self.assertEqual(len(values), 129)
            for i, z in enumerate(phases):
                a, b, c = values[2*i:2*i+3]
                recovered = complex(cmath.phase(b/a), cmath.phase(c/a))
                self.assertLess(abs(recovered-z), 2e-14)
                self.assertAlmostEqual(abs(c), 1)
            for n in (0, 1, 7, 63):
                other = records(phases[:n] + [-z for z in phases[n:]], m)
                self.assertEqual(values[:2*n+1], other[:2*n+1])
                self.assertNotEqual(values[2*n+1:2*n+3], other[2*n+1:2*n+3])

    def test_spatial_rotation_and_inverse(self):
        for k in range(37):
            z = cmath.rect(1, math.tau*k/37)
            p = spatial(z, (0, 0, 1), math.pi/2)
            self.assertLess(math.dist(p, (z.real, z.imag, 0)), 1e-14)
            for v in ((0, 0, 1), (3, -4, 2), (0, 0, 0)):
                for t in (-1, 0, 0.01, 0.7, math.pi/2, math.pi):
                    w = spatial(z, v, t)
                    self.assertAlmostEqual(math.hypot(*w), math.hypot(*v))
                    self.assertLess(math.dist(v, spatial(z, w, -t)), 1e-14)

    def test_minimax_and_extreme_chords(self):
        for r in (0, 0.125, 1, 3):
            for eps in (0, 0.01, 0.125, 0.3, 1, 8):
                q = min(r, eps)
                limit = math.sqrt(r*q)
                a, b = complex(r, 0), point(r, r-2*q, True)
                self.assertAlmostEqual(abs(a-b), 2*limit)
                estimate = chord_centre(r, r-q, eps, True)
                for z in (a, b):
                    self.assertAlmostEqual(abs(z-estimate), limit)
                for i in range(65):
                    x = r*(i-32)/32
                    for upper in (False, True):
                        z = point(r, x, upper)
                        for j in (-1, -0.5, 0, 0.5, 1):
                            t = x + eps*j
                            y = chord_centre(r, t, eps, z.imag >= 0)
                            self.assertLessEqual(abs(y-z), limit+1e-12)


if __name__ == "__main__":
    unittest.main()
