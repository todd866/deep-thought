# Extra outcomes cannot replace the early sign

In the [four-sign experiment](SQUARE_BLOCKFLOW.md), allow **any finite-outcome measurement within each of Alice's two blocks**. Outcomes of one block may only be used after the other measurement has been chosen. Shared classical randomness and both initial computational parity labels are allowed. Bob may choose any simultaneous X/Z pattern. Every resulting answer law still has a classical simulation. Thus the optimal magic-square score remains 8/9. At perfect four-sign correlation one timely sign still allows at least (7+√2)/9.

This covers arbitrary positive operator valued measures (POVMs) including complex effects on Alice's side. It assumes a product of the two block measurements conditional on classical choices. A joint ancilla entangled across blocks would change that assumption. Tilted measurements on Bob's side remain outside this result.

## The cut for arbitrary answers

The only Alice operators probed by Bob's measurements are diagonal entries and YYYY. Both preserve the two block parities. Compressing each block effect into the corresponding two-dimensional sector preserves all relevant statistics. Use logical Z and X as in the [projective calculation](SQUARE_BLOCKFLOW.md). A nonzero first-block effect has form p(I+xZ+uX+wY). Sample it with probability p, half its trace. Then x²+u² ≤ 1 and both x and u have mean zero by completeness. Independently sample the other block's effect with probability q and coordinates y,v. All expectations below condition on the sector and measurement choices. Logical Y components drop out.

For raw answer h consisting of these two outcomes the conditional computational law is dₕ(i,j)=pq(1+ix)(1+jy). The conditional law given Bob's X product R is pq+R tₕ with tₕ=cpquv. The flow now needs 2(pq+tₕ) at answer h. As before, cutting on an arbitrary subset and its complement gives the necessary and sufficient inequality

$$E_{i,j}|\sum_h f(h)d_h(i,j)| + |\sum_h f(h)t_h| ≤ 1$$

for every sign assignment f on the answers. Here the two word signs are fair and independent. Dualize the first absolute value with a sign function g on the **four words**. Maximizing over f then gives the equivalent tests

$$E|D_g(x,y)+s c u v| ≤ 1,\qquad
D_g=E_{i,j}[g(i,j)(1+ix)(1+jy)],\quad s=±1.$$

This leaves only sixteen g regardless of the number of outcomes. Constants work by independence and zero means. For a single word coordinate, condition on the first effect and use the chord between v=±1 to bound the average by max(|x|,|cu|) ≤ 1, exchanging blocks if needed. For parity use |xy|+|uv| ≤ 1. Relabelling signs and negating g reduce the remaining cases to D=(1+x+y−xy)/2.

## An exact inequality for the exceptional word

Put

$$k(z)=z²(1-z²)[250+(1-z²)(300+600z-100z²)],$$
$$h(z)=250+500z+z²(1-z²)(125+75z+500z²).$$

For any real r with r² ≤ (1−x²)(1−y²) the following bound holds throughout the square |x|,|y| ≤ 1.

$$1000|D+r| ≤ 1000+k(x)y+k(y)x+[h(x)+h(y)]r.$$

Set r=scuv. By independence and the zero coordinate means, every added term on the right has expectation zero. This proves the last cut. In particular no symmetry of either outcome distribution is required.

The [integer certificate](square_povm.py) verifies the bound as follows. For each sign e form A=1000+k(x)y+k(y)x+1000eD and B=h(x)+h(y)+1000e. Verify A ≥ 0 and A²−B²(1−x²)(1−y²) ≥ 0. These imply A+Br ≥ 0 for both signs. Symmetry allows |y| ≤ |x|. Substitute x=aL and y=bLT for each sign pair a,b and L,T in [0,1].

For degrees n,m multiply tensor Bernstein coefficients by n!m!. The monomial Lⁱ contributes binom(k,i)i!(n−i)! at index k in its variable, and likewise for T. These bases are nonnegative. If necessary split each variable at 1/2 by repeated adjacent sums with powers of two to clear denominators. All sixteen polynomials pass, thirteen on the whole parameter square and three after a single split into quarters. The search for coefficients used floating point. Verification uses integers and covers the continuum.

Run `python3 -B -m models.square_povm` to reproduce the certificate. [Tests](test_square_povm.py) check the basis transformation, subdivision, rejection of a negative polynomial and the [generalized flow](square_blockflow.py) on three- and four-outcome examples. The proof uses a Python arithmetic check and a written reduction. It has not been formalized in Lean.

[Classifying tilted readouts](SQUARE_TILT.md) extends the simulation to 31 of the 35 two-parity reporting spaces for all real projective angles.
