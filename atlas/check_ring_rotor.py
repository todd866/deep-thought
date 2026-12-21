"""Dyadic integer simulation. No phase wrapping or floating-point operations."""
from itertools import product

tests = 0
for width in (3, 8, 12):
    for bits in product(range(2), repeat=4):
        marks = range(2 * width, 2 * width + 4 * (width + 1), width + 1)
        v = [0] * (2 * width)
        for bit in bits:
            v.extend(bit * (-1)**i for i in range(width + 1))
        for _ in range(width):
            v = [a-b for a, b in zip(v, v[1:]+[0])]
        scale = 2**width
        initial = v.copy()
        m, p = [0]*len(v), [0]*len(v)
        history = []
        for t in range(161):
            assert all(a+b == c << t for a,b,c in zip(v,m,initial))
            if t >= width:
                assert max(map(abs, v)) * (2**width) <= scale
                for u, old in history:
                    for i,bit in zip(marks,bits):
                        error = p[i] - (old[i] << (t-u)) - (t-u)*bit*scale
                        assert abs(error) * 2**width <= 4*scale
                        tests += 1
                if t in (width, width+1, 32, 64, 128):
                    history.append((t,p))
            pairs = list(zip(v,v[1:]+[0]))
            m = [2*z+a-b for z,(a,b) in zip(m,pairs)]
            p = [2*q+z for q,z in zip(p,m)]
            v = [a+b for a,b in pairs]
            scale *= 2
print(tests, "exact interval checks passed")
