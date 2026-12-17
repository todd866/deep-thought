from fractions import Fraction as F
from itertools import combinations_with_replacement, combinations
from math import isqrt
from models.square_volume import binary_determinant_bound, binary_control_upper_squared
from unittest import TestCase

from models.square_price import menu_squares
from models.square_volume import frame, volume_squared_bound


class VolumeTest(TestCase):
    def test_symmetric(self):
        for k in range(-50,101):
            r = F(k,100)
            det,three,four,d = frame(r,r,r)
            self.assertEqual((three,four),menu_squares(r)[1:])
            self.assertEqual(four-three,d)
            self.assertEqual(det,(1-r)**2*(1+2*r))

    def test_asymmetric(self):
        active = inactive = 0
        for a,b,c in combinations_with_replacement([F(i,8) for i in range(-8,9)],3):
            if 1+2*a*b*c < a*a+b*b+c*c:
                continue
            det,three,four,d = frame(a,b,c)
            self.assertEqual(four-three,d)
            # Round the weakest binary optimum down to three decimal places.
            bmin = F(isqrt(int((2-2*max(abs(a),abs(b),abs(c)))*10**6)),1000)
            controls = dict.fromkeys(combinations(range(4),2),bmin)
            self.assertLessEqual(binary_determinant_bound(controls),det)
            self.assertGreaterEqual(binary_control_upper_squared(controls),three)
            self.assertGreaterEqual(det,(3*d)**3)
            self.assertGreaterEqual(three,F(8,3))
            self.assertLessEqual(four,4)
            if d:
                active += 1
            elif det:
                inactive += 1
        self.assertGreater(active,10)
        self.assertGreater(inactive,10)

    def test_calibration(self):
        self.assertEqual(volume_squared_bound(F('1.73'),F('1.64')), (3*F('0.3033'))**3)
        self.assertEqual(volume_squared_bound(F('1.6'),F('1.7')),0)
        with self.assertRaises(ValueError):
            volume_squared_bound(2,F('1.64'))
        with self.assertRaises(ValueError):
            frame(1,1,-1)

    def test_binary_controls(self):
        controls = dict.fromkeys(combinations(range(4),2),F('1.41'))
        upper = binary_control_upper_squared(controls)
        self.assertEqual(upper,F('8.0476')/3)
        self.assertLess(upper,F('1.73')**2)
        controls[0,1] = F('1.45')
        with self.assertRaises(ValueError):
            binary_control_upper_squared(controls)

    def test_direct_control(self):
        controls = dict.fromkeys(combinations(range(4),2),F('1.41'))
        self.assertGreater(binary_determinant_bound(controls),F('0.9998'))
