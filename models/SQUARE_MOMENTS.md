# When a longer record breaks a circle into points

In the [hidden-target switching rule](SQUARE_SEED.md) the reader loses the initial target. What can a longer block restore? Here a record of length $n$ means its **probability law** across independent blocks. One observed word cannot determine these probabilities.

Use $d$ real coordinates $x_i$ in $(-1,1)$. On each trial draw a fresh event $(i,s)$ with probability $(1+s x_i)/(2d)$ for sign $s=\pm1$. Start each block with an independent uniform target among those $2d$ events. Log a hit bit, switching the target's sign after each hit. Its coordinate stays fixed throughout the block. At $d=2$ these are the original four events. Higher $d$ defines a new probability model.

**The entire word law is equivalent to the first $\lfloor n/2\rfloor$ power sums of the squared coordinates.** Consequently $2d$ is the shortest length that always determines the preparation up to permutation and independent sign flips. Those symmetries persist at every length.

## Why every second bit matters

Conditional on the starting target, a word probability is a polynomial of degree at most $n$ in its single coordinate. Averaging over the two starting signs removes all odd powers. Averaging over coordinates gives a linear combination of $p_j=\sum_i x_i^{2j}$ with $2j\le n$. Conversely the probabilities $H_{2k}$ of initial runs of hits are available by marginalising the full word law. Because successive hits alternate signs,

$$d(2d)^{2k}H_{2k}=\sum_i(1-x_i^2)^k=\sum_{j=0}^k(-1)^j\binom kj p_j.$$

The last coefficient is a unit and $p_0=d$. Recursive inversion recovers every stated sum. In particular adding an odd final bit can improve sampling precision but cannot distinguish any new pair of exact laws.

For $k=d$, the monic polynomial with roots $x_i^2$ has descending coefficients $c_0=1$ and $c_k=-\sum_{j=1}^k c_{k-j}p_j/k$, by comparing coefficients in the logarithmic derivative of $\prod_i(1-x_i^2 z)$. To see necessity start with distinct squared roots strictly between zero and one. Perturb only the constant coefficient of the monic root polynomial. Choose disjoint intervals around each root with opposite signs at their endpoints. All sufficiently small perturbations preserve the signs and hence all $d$ real roots inside those intervals. The first $d-1$ sums remain fixed while the multiset changes.

At points with distinct nonzero magnitudes, the first $k\le d$ sums have Jacobian of rank $k$. Any $k$ columns give a Vandermonde determinant in the squared entries times the selected coordinates and $\prod_{j=1}^k 2j$. Thus locally the indistinguishable set has dimension $d-k$. For a fixed positive law the Fisher matrix has the same rank, since it is the probability Jacobian weighted by a positive diagonal matrix and the two descriptions are related by linear maps in both directions.

## Three coordinates and the singular record

Fix $0<\rho^2=p_1<1$. With two or three bits the indistinguishable set is a sphere of radius $\rho$. At four or five bits also fix $c=p_2/p_1^2$. Put $u_i=x_i^2/\rho^2$. The $u_i$ lie in the probability triangle $\sum u_i=1$, $u_i\ge0$. In its plane the second constraint is a circle about the barycentre of squared radius $c-1/3$.

| $c$ | Preparations with the same law |
|---|---|
| $1/3$ | Eight points |
| $(1/3,1/2)$ | Eight disjoint circles |
| $1/2$ | Four great circles joined into a connected graph with 13 independent loops |
| $(1/2,1)$ | Six disjoint circles |
| $1$ | Six points |

Below first contact with the sides, the circle has eight independent sign lifts. At contact it meets the three side midpoints. The eight lifted circles are glued in pairs at the missing sign. Their adjacency graph is the connected cube. This gives 12 vertices, 24 arcs and $24-12+1=13$ independent loops. The great circles can also be seen directly. For coordinates $a,b,c'$ the product

$$(a+b+c')(-a+b+c')(a-b+c')(a+b-c')=p_1^2-2p_2$$

vanishes exactly at contact. Above contact the triangle cuts the circle into three arcs around the vertices. On each arc the dominant coordinate keeps a fixed sign. The other two signs flip at different ends, joining four lifts into a circle. This gives two circles per vertex. At the outer limit only the vertices remain.

For example $(1,9,-10)/16$ and $(5,6,-11)/16$ are on the same singular graph. Their five-bit laws coincide on all 32 words. Their six-hit probabilities differ. At six bits a generic three-coordinate preparation leaves 48 points, one for each signed permutation. Repeated or zero magnitudes reduce that count.

[Exact decoder and graph](square_moments.py) and [tests](test_square_moments.py) verify the example, the original two-bit law, polynomial recovery including repeated roots, and the graph incidence counts. The general identification and topology arguments are written proofs. These results describe ambiguities in repeated observations. They do not assert that a physical system traverses the indistinguishable set.

[Unequal rates](SQUARE_RATES.md) allow labelled recovery. A fixed infinite model leaves a Cantor set of preparations invisible at every finite horizon.
