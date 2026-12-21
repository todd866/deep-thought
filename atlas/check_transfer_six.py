"""Independent sparse propagation, optional SciPy check of the six-site examples."""
from math import pi, sqrt
import numpy as np
from scipy.sparse import csr_matrix, diags, eye, kron
from scipy.sparse.linalg import expm_multiply

from test_transfer_purity import H_local, H_endpoints, dephase_table, path_edges


def check(H, edges, weight, gap, direct):
    n = 6
    R = np.array(dephase_table(n, edges, [weight]*len(edges)))
    Rflat = R.ravel()
    Id = eye(64)
    G = -1j*(kron(csr_matrix(H),Id)-kron(Id,csr_matrix(H).T))-diags(Rflat)
    y = np.zeros(4096, complex)
    y[0] = 1
    rho = expm_multiply((pi/2)*G, y).reshape((64,64))
    assert abs(np.trace(rho)-1) < 1e-11
    assert np.max(abs(rho-rho.conj().T)) < 1e-11
    assert min(np.linalg.eigvalsh(rho)) > -1e-11
    f, p = rho[-1,-1].real, np.vdot(rho,rho).real
    budget = 6*pi
    bound = sqrt(budget/(budget+4*gap))
    if direct:
        assert min(f,p) > 1-1e-11
    else:
        assert f <= bound
        assert gap*(1+f-rho[0,0].real)**2 <= budget*(1-p)
    print(f'f={f:.9f} purity={p:.9f}', 'direct' if direct else f'ceiling={bound:.9f}')


if __name__ == '__main__':
    path = path_edges(6)
    check(H_local(6), path, 1, 1, False)
    check(H_local(6), path+((5,0),), 5/6, 5/3, False)
    check(H_endpoints(6), path, 1, 1, True)
