"""Finite checks for the viscous shear forecast. No external dependencies."""
from fractions import Fraction as Q
from math import comb, cos, exp, factorial, pi, sin, sqrt


def moment(k):
    # Constant term of cos(x)^(2k).
    return Q(comb(2*k, k), 4**k)


def terms(n):
    # <cos² x (1+cos² x/3)^n>/n!
    return sum(Q(comb(n, j), 3**j)*moment(j+1) for j in range(n+1))/factorial(n)


COEFS = [terms(i) for i in range(21)]


def bracket(lam):
    # Odd and even Taylor truncations bound exp(-x), x >= 0.
    low = sum(COEFS[i]*(-lam)**i for i in range(20))
    return low, low+COEFS[20]*lam**20


def cutoff():
    lo, hi = Q(0), Q(1)
    for _ in range(42):
        mid = (lo+hi)/2
        lower, upper = bracket(mid)
        if lower > Q(1, 4):
            lo = mid
        elif upper < Q(1, 4):
            hi = mid
        else:
            raise AssertionError('insufficient precision')
    assert bracket(lo)[0] > Q(1, 4) > bracket(hi)[1]
    print('threshold interval', lo, hi)
    print('lambda', float(lo), float(hi), 'sqrt', sqrt(float(lo)), sqrt(float(hi)))
    return float(lo)


def initial(j, width):
    # a(x) exp(i j sin x) via periodic trapezoidal quadrature.
    N = 8*width
    xs = [2*pi*i/N for i in range(N)]
    def coefficient(k):
        return sum(cos(x)**2*cos(j*sin(x)-k*x) - sin(x)/j*sin(j*sin(x)-k*x)
                   for x in xs)/N
    tape = [coefficient(k) for k in range(-width, width+1)]
    assert abs(tape[width]) < 1e-12
    norm = sum(v*v for v in tape)
    assert abs(norm-(3/8+1/(2*j*j))) < 1e-10
    return tape


def response(j, lam, width, steps):
    # Real Fourier coefficients. Galerkin truncation, classical RK4.
    nu, dt = lam/(j*j), 1/steps
    diag = [-nu*(k*k+j*j) for k in range(-width, width+1)]
    def rhs(t, x):
        drift = (j/2)*exp(-nu*t)
        return [a*b+drift*(n-p) for a,b,n,p in
                zip(diag,x,x[1:]+[0],[0]+x[:-1])]
    def add(x, dx, factor):
        return [a+factor*b for a,b in zip(x,dx)]
    x = initial(j, width)
    for i in range(steps):
        t = i*dt
        a = rhs(t, x)
        b = rhs(t+dt/2, add(x, a, dt/2))
        c = rhs(t+dt/2, add(x, b, dt/2))
        d = rhs(t+dt, add(x, c, dt))
        x = [u+dt*(v+2*w+2*z+y)/6 for u,v,w,z,y in zip(x,a,b,c,d)]
    assert abs(x[width]) <= exp(-lam)+1e-10
    return x[width]


def checks():
    assert Q(17,16)**8 < 2
    for m in range(1, 129):
        size = sum(comb(m,k) for k in range(m//16+1))
        assert size**8 < 2**(3*m)
    lam = cutoff()
    for j in (1, 2, 4, 8, 16, 32):
        for scale in (1/32, lam, 1.5):
            steps = max(160, j*12)
            a = response(j, scale, 2*j+16, steps)
            b = response(j, scale, 2*j+22, 2*steps)
            assert abs(a-b) < 2e-6
            if scale == 1/32:
                assert b > .25
            if scale == lam:
                print('j', j, 'at limiting cutoff', f'{b:.9f}', 'delta', f'{abs(a-b):.2g}')
            if scale == 1.5:
                assert b < .25


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    checks()
