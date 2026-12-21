"""Exact integer certificates for calibrated geometric overlap approximation."""
from fractions import Fraction
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def system(n, a, error):
    """Return scale, diagonal, and minus the off-diagonal of scale*(I+error*T^-1)."""
    if n < 1 or not 0 <= a < 1 or error < 0:
        raise ValueError("need positive horizon, 0 <= a < 1 and nonnegative error")
    p, q = a.numerator, a.denominator
    u, v = error.numerator, error.denominator
    scale = v * (q*q - p*p)
    end = scale + u*q*q
    return scale, [end] + [end + u*p*p]*(n-1) + [end], u*p*q


def certificate(n, a, error):
    scale, diag, b = system(n, a, error)
    theta = [1, diag[0]]
    for d in diag[1:]:
        theta.append(d*theta[-1] - b*b*theta[-2])
    require(all(t > 0 for t in theta))
    det = theta[-1]
    # Integer adjugate. Verify it independently by sparse multiplication.
    H = [[theta[min(i, j)] * b**abs(i-j) * theta[n-max(i, j)]
          for j in range(n+1)] for i in range(n+1)]
    for i, row in enumerate(H):
        for j, entry in enumerate(row):
            prev = H[i-1][j] if i else 0
            after = H[i+1][j] if i < n else 0
            require(diag[i]*entry - b*(prev+after) == (det if i == j else 0))
    # Mixed differences give the weight of each interval [i,j].
    minimum = 0
    for i in range(n+1):
        for j in range(i, n+1):
            weight = H[i][j]
            if i:
                weight -= H[i-1][j]
            if j < n:
                weight -= H[i][j+1]
            if i and j < n:
                weight += H[i-1][j+1]
            require(weight >= 0)
            minimum += weight * ((j-i+1) % 2)
    require(minimum == sum((-1)**(i+j)*entry for i, row in enumerate(H)
                           for j, entry in enumerate(row)))
    # Positive iff error*s'*(T+error*I)^(-1)*s exceeds one.
    return n*det - scale*minimum


def signed_test(n, a, error, signs):
    """Independent tridiagonal elimination, with exact integer residual checks."""
    scale, diag, b = system(n, a, error)
    if len(signs) != n+1 or any(abs(x) != 1 for x in signs):
        raise ValueError("need one sign per observation")
    minors = [1, diag[0]]
    rhs = [signs[0]]
    for i in range(1, n+1):
        rhs.append(signs[i]*minors[-1] + b*rhs[-1])
        minors.append(diag[i]*minors[-1] - b*b*minors[-2])
    det = minors[-1]
    y = [0]*(n+2)
    for i in range(n, -1, -1):
        y[i], rem = divmod(rhs[i]*det + b*minors[i]*y[i+1], minors[i+1])
        require(rem == 0)
    for i in range(n+1):
        require(diag[i]*y[i] - b*((y[i-1] if i else 0)+y[i+1]) == det*signs[i])
    return n*det - scale*sum(x*t for x, t in zip(signs, y))


def bracket(n, a, places):
    signs = [(-1)**i for i in range(n+1)]
    den = 10**places
    lo, hi = 0, den
    while hi-lo > 1:
        mid = (hi+lo)//2
        if signed_test(n, a, Fraction(mid, den), signs) >= 0:
            hi = mid
        else:
            lo = mid
    for endpoint, direction in ((lo, -1), (hi, 1)):
        error = Fraction(endpoint, den)
        z = certificate(n, a, error)
        require(z == signed_test(n, a, error, signs))
        require(z < 0 if direction < 0 else z >= 0)
    return lo, hi


def check():
    for n in range(1, 7):
        for a in (Fraction(0), Fraction(1, 20), Fraction(2, 3), Fraction(99, 100)):
            for error in (Fraction(0), Fraction(1, 100), Fraction(1, 2)):
                require(certificate(n, a, error) == max(
                    signed_test(n, a, error, s) for s in product((-1, 1), repeat=n+1)))
        require(certificate(n, Fraction(0), Fraction(1, n)) == 0)
    for a in (Fraction(1, 20), Fraction(2, 3), Fraction(99, 100)):
        require(certificate(1, a, 1-a) == 0)


if __name__ == "__main__":
    check()
    digits = 15
    low, high = bracket(100, Fraction(1, 20), digits)
    print(f"0.{low:015d} < threshold <= 0.{high:015d}")
