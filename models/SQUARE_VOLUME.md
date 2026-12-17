# What can a fourth reply certify?

Keep one Bell pair and the same three unit projective axes on Bob's side across all trials of a [single row](SQUARE_PLANE.md). Let $G$ be their Gram matrix, $V=\sqrt{\det G}$ their parallelepiped volume and $R_k$ Alice's optimal sum of correlations with at most $k$ replies. Then

$$
V ≥ [3(R_4^2-R_3^2)]^{3/2}.
$$

Orthogonal directions attain equality. Any positive gain proves full span under these assumptions. Zero gain is inconclusive. With all pairwise dot products −1/4 the squared scores both equal 10/3 yet $V^2=25/32$. The span is in Bloch space. The local Hilbert space is two-dimensional throughout.

## Recover the distance to the nearest face

The [enclosing ball reduction](SQUARE_PRICE.md#a-bound-for-any-finite-cloud) gives the following identity for any simplex whose smallest enclosing ball needs all vertices. Let $d$ be the distance from its center to the boundary. Then $R^2-R_-^2=d^2$. The contact point in the previous argument gives one inequality. For the other, project the center onto each facet plane. Its vertices lie on a sphere there of squared radius at most $R^2-d^2$. The projected center need not lie inside that facet.

## The determinant estimate

More generally take a regular simplex of $m+1$ vertices $s_i$ of squared length $m$ with pairwise product −1 in dimension $m≥2$. Transform its columns by an invertible matrix $A$. After a rotation or reflection we may use $P=(A^TA)^{1/2}$ instead. The barycentric functions of the transformed simplex are $(1+s_i^T P^{-1}x)/(m+1)$ since they give the correct values on every vertex. If every vertex is needed, evaluate them at the ball center. Each value is at least $d$ times the gradient length. Consequently

$$
1 ≥ \frac{d}{m+1}\sum_i ‖P^{-1}s_i‖
≥ \frac{d}{\sqrt m}\operatorname{tr}(P^{-1})
≥ d\sqrt m\, |\det A|^{-1/m}.
$$

The middle step projects onto the unit directions $s_i/\sqrt m$ and uses $\sum_i s_i s_i^T=(m+1)I$, verified by acting on each vertex. The last uses the arithmetic and geometric means of the inverse singular values. Thus the volume ratio to the reference simplex is at least $(m d^2)^{m/2}$. When the full set is unnecessary, including all singular transforms, use zero for the squared score difference. Taking the four even sign words and the three axes as columns of $A$ gives the row claim.

## What must actually be measured?

A lower bound $L$ on a four-word score and an **upper** bound $U$ on the best three-word score give a conservative squared gap $\max(0,L^2-U^2)$ for nonnegative bounds. Two observed scores alone do not give this. A deliberately poor three-word strategy can manufacture an apparent gain.

One control uses all six two-word menus. The largest score for a specified pair is half its target distance. Opposite tetrahedron edges have squared lengths summing to 16 because they measure the sum and difference of the same unit axes. If every binary menu achieves at least $b≥0$, each squared length is at most $16-4b^2$. Any three-word law has variance at most $(16-4b^2)/3$ by the pairwise variance formula and $\sum p_i^2≥1/3$. This bounds $R_3^2$ without assuming the tested measurements are optimal.

For example take simultaneous lower bounds $b=1.41$ and $L=1.73$. They certify $V≥0.8984$ via the gap. **The binary controls alone give a stronger volume estimate here.** They imply $|G_{ij}|≤u=1-b^2/2$ off the diagonal, so $V^2≥1-3u^2-2u^3>0.9998$. The four-word trial adds evidence that the extra reply is useful. The volume bound from the gap also applies when an independent three-word ceiling is available without binary data.

These are hypothetical population bounds. A finite experiment needs simultaneous uncertainty bounds and checks that the state and Bob's axes remain fixed across menus. No device-independent dimension claim follows.

[Exact calculator](square_volume.py) and [tests](test_square_volume.py) compare squared radii computed independently from triangles and from the four-point circumcenter. With $a=(G_{23},G_{31},G_{12})$, the center has coordinates $G^{-1}a$ in the axis basis by expanding equal squared distances. The tests cover 507 ordered-by-size feasible triples on an eighth-step grid, including 142 with a strict gain and 332 full-rank cases without one. These counts describe the grid only.

The [randomized triple CHSH protocol](SQUARE_DRIFT.md) pools the binary controls to test the all-planar hypothesis even when the axes drift between trials.
