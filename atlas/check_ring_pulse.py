"""Signed periodic signals, exact carry and count, no floating point."""
from itertools import product

checks = 0
for m in range(1, 6):
    for x in product((-1, 0, 1, 2), repeat=m):
        v = list(x)
        count = [0]*m
        carry = [0]*m
        integral = [0]*m
        weight = sum(x)
        clipped = min(m,max(0,weight))
        radius, spread = 0, 0
        for t in range(1,49):
            v = [a+b for a,b in zip(v,v[1:]+v[:1])]
            scale = 1 << t
            for i,z in enumerate(v):
                integral[i] = 2*integral[i]+z
                carry[i] = 2*carry[i]+z
                if carry[i] >= scale:
                    carry[i] -= scale
                    count[i] += 1
                assert integral[i] == count[i]*scale + carry[i]
            radius = max(2*radius,max(abs(m*z-t*weight*scale) for z in integral))
            spread = max(2*spread,max(integral)-min(integral))
            assert (max(count)-min(count))*scale < spread+scale
            for i,n in enumerate(count):
                deviation = (m*n-t*clipped)*scale
                assert -radius-m*scale < deviation <= radius
                if weight == clipped:
                    assert m*abs(carry[i]) <= 2*radius+m*scale
                checks += 1
print(checks, "exact site checks passed")
