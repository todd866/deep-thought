"""Emit integer certificates for SquareParityKernel.lean to standard output."""
import sys
from math import comb, lcm
from models.square_parity_order import certificate


def emit(r, tail):
    sign,q,weights = certificate(r,tail)
    scale = lcm(*(v.denominator for v in weights.values()))
    nodes = sorted(weights)
    # Oddness has Newton coefficients 0,1,-2,4,... . Replace the final
    # coefficient by interpolating at the last node, clearing denominators.
    end = nodes[-1]
    den = comb(end,r)
    coeff = [0]+[(-2)**(j-1)*den for j in range(1,r)]
    residual = den*(end%2)-sum(c*comb(end,j) for j,c in enumerate(coeff))
    assert residual%den==0
    coeff.append(residual//den)
    law = [(k,int(weights[k]*scale)) for k in nodes]
    terms = [(max(c,0),max(-c,0)) for c in coeff]
    print(f'theorem order{r}{"Tail" if tail else "Base"} :')
    print(f'    check {r} {str(sign>0).lower()} {scale} {den} {int(q*scale)}')
    print(f'      {law}')
    print(f'      {terms} = true := by decide +kernel\n')


if __name__ == '__main__':
    print('import SquareParityKernel\nnamespace DeepThought.SquareParityKernel')
    for order in (map(int,sys.argv[1:]) if sys.argv[1:] else range(1,65)):
        for endpoint in (False,True):
            emit(order,endpoint)
            print(f'#print axioms order{order}{"Tail" if endpoint else "Base"}')
    print('end DeepThought.SquareParityKernel')
