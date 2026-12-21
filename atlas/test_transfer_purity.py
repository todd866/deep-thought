"""Path dephasing with local X drive: purity-linked transfer bound (lambda=1)."""
import unittest
from math import pi


def path_edges(n):
    return tuple((i, i + 1) for i in range(n - 1))


def dephase_table(n, edges, weights):
    dim = 1 << n
    tab = [[0.0] * dim for _ in range(dim)]
    for x in range(dim):
        dx = [((x >> i) & 1) for i in range(n)]
        for y in range(dim):
            if x == y:
                continue
            dy = [((y >> i) & 1) for i in range(n)]
            d = [a - b for a, b in zip(dx, dy)]
            tab[x][y] = sum(w * abs(d[i] - d[j]) for w, (i, j) in zip(weights, edges))
    return tab


def H_local(n):
    dim = 1 << n
    H = [[0.0] * dim for _ in range(dim)]
    for k in range(dim):
        for i in range(n):
            kp = k ^ (1 << i)
            H[k][kp] += 1.0
    return H


def H_endpoints(n):
    dim = 1 << n
    last = dim - 1
    H = [[0.0] * dim for _ in range(dim)]
    H[0][last] = H[last][0] = 1.0
    return H


def mat_mul(A, B):
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)
    ]


def madd(A, B, s=1.0):
    n = len(A)
    return [[A[i][j] + s * B[i][j] for j in range(n)] for i in range(n)]


def drho(rho, H, R):
    dim = len(rho)
    comm = mat_mul(H, rho)
    rH = mat_mul(rho, H)
    out = [[0j] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(dim):
            out[i][j] = -1j * (comm[i][j] - rH[i][j]) - R[i][j] * rho[i][j]
    return out


def rk4(rho, H, R, dt):
    k1 = drho(rho, H, R)
    k2 = drho(madd(rho, k1, dt / 2), H, R)
    k3 = drho(madd(rho, k2, dt / 2), H, R)
    k4 = drho(madd(rho, k3, dt), H, R)
    acc = madd(k1, k2, 2.0)
    acc = madd(acc, k3, 2.0)
    acc = madd(acc, k4, 1.0)
    return madd(rho, acc, dt / 6)


def pure_zero(n):
    dim = 1 << n
    rho = [[0j] * dim for _ in range(dim)]
    rho[0][0] = 1.0
    return rho


def evolve(n, H, edges, weights, steps=120, T=pi / 2):
    weights = list(weights)
    R = dephase_table(n, edges, weights)
    rho = pure_zero(n)
    dt = T / steps
    for _ in range(steps):
        rho = rk4(rho, H, R, dt)
    return rho


def purity(rho):
    return sum(abs(rho[i][j]) ** 2 for i in range(len(rho)) for j in range(len(rho)))


def transfer_bound_lhs_rhs(n, rho):
    last = (1 << n) - 1
    f = rho[last][last].real
    rho00 = rho[0][0].real
    lhs = (1.0 + f - rho00) ** 2
    P = purity(rho)
    rhs = 2 * n * (pi / 2) * (1.0 - P)
    return f, rho00, P, lhs, rhs


class TransferPurity(unittest.TestCase):
    def test_path_local_drive_respects_bound(self):
        for n in (2, 3):
            edges = path_edges(n)
            w = [1.0] * len(edges)
            rho = evolve(n, H_local(n), edges, w)
            f, rho00, P, lhs, rhs = transfer_bound_lhs_rhs(n, rho)
            self.assertGreater(f, 0.0)
            self.assertLess(f, 1.0)
            self.assertLess(lhs, rhs + 1e-6)

    def test_endpoint_drive_violates_bound(self):
        for n in (2, 3):
            edges = path_edges(n)
            w = [1.0] * len(edges)
            rho = evolve(n, H_endpoints(n), edges, w)
            f, rho00, P, lhs, rhs = transfer_bound_lhs_rhs(n, rho)
            self.assertAlmostEqual(P, 1.0, places=8)
            self.assertGreater(f, 0.99)
            self.assertGreater(lhs, rhs + 0.1)


if __name__ == "__main__":
    unittest.main()