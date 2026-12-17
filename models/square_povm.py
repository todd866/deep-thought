"""Integer certificates for simultaneous qubit effects on Alice's two blocks."""
from math import comb, factorial


class Poly(dict):
    def __add__(self, other):
        p = Poly(self)
        for k, a in polynomial(other).items():
            p[k] = p.get(k, 0) + a
        return Poly({k: a for k, a in p.items() if a})

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        p = Poly()
        for (i,j), a in self.items():
            for (k,l), b in polynomial(other).items():
                key = i+k, j+l
                p[key] = p.get(key, 0) + a*b
        return Poly({k: a for k, a in p.items() if a})

    __rmul__ = __mul__


def polynomial(value):
    return value if isinstance(value, Poly) else Poly({(0,0): value})


X = Poly({(1,0): 1})
Y = Poly({(0,1): 1})


def constraints(x, y):
    def k(z):
        return z*z*(1-z*z)*(250+(1-z*z)*(300+600*z-100*z*z))

    def h(z):
        return 250+500*z+z*z*((1-z*z)*(125+75*z+500*z*z))

    for sign in (-1, 1):
        a = 1000+k(x)*y+k(y)*x+sign*500*(1+x+y-x*y)
        b = h(x)+h(y)+sign*1000
        yield a
        yield a*a-b*b*(1-x*x)*(1-y*y)


def bernstein(p):
    n = max(i for i,j in p)
    m = max(j for i,j in p)
    def basis(d, i):
        return [comb(k,i)*factorial(i)*factorial(d-i) for k in range(d+1)]
    rows = [[0]*(m+1) for _ in range(n+1)]
    for (i,j), a in p.items():
        right = basis(m,j)
        for k, b in enumerate(basis(n,i)):
            if b:
                for l in range(j,m+1):
                    rows[k][l] += a*b*right[l]
    return rows


def halves(rows):
    left, right = [], []
    for row in rows:
        a, b = [], []
        while row:
            a.append(row[0] << (len(row)-1))
            b.append(row[-1] << (len(row)-1))
            row = [x+y for x,y in zip(row,row[1:])]
        left.append(a)
        right.append(b[::-1])
    return left, right


def certify(rows, depth=12, path=''):
    if min(map(min, rows)) >= 0:
        return 1
    if not depth or rows[0][0] < 0:
        raise ArithmeticError(path, rows[0][0] < 0)
    return sum(certify(list(zip(*piece)), depth-1, path+str(2*i+j))
               for i, half in enumerate(halves(rows))
               for j, piece in enumerate(halves(list(zip(*half)))))


def certificate():
    """By symmetry take |y| <= |x|. Parameterize by two unit intervals."""
    return {(a,b): tuple(certify(bernstein(p)) for p in constraints(a*X,b*X*Y))
            for a in (-1,1) for b in (-1,1)}


if __name__ == '__main__':
    print(certificate())
