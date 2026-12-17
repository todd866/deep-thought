# Four locally optimal triangles cannot coexist

Use the [private cue network game](SQUARE_RING.md) with uniform sampling on the edges of the complete graph on $n≥3$ vertices. Keep the independent state and the requirement that for each cue Bob's settings lie in a plane. Different cues can use different planes.

For four vertices the exact win rate is **84.45825%** rounded to five decimal places. Each triangle by itself allows **84.75299%**. Averaging the four separate triangle bounds is strictly loose. One shared plane with center lines spaced every 45° attains the true optimum.

The calibration comparison also changes with size. The product of game deficit and squared calibration sensitivity diverges at **every vertex** as $n$ increases, despite the symmetry of the graph and equal sampling weights. This is a fixed-total-weight comparison.

## A common estimate for all sizes

Write $p=1/2+F\sqrt2/4$ and $h(z)=(1+\sqrt{(1+z)/2})/2$. Fix any deterministic cue frames as in the [edge estimate](SQUARE_SWAP.md). At vertex $i$ let $u_i$ be the center axis and $w_i$ a perpendicular in its plane. Let $s_{ij}w_i$ be the rounded leaf for vertex $j$, with $s_{ij}=±1$. For the overlap matrix $M$ of the rounded frames on edge $ij$ put

$$
z_{ij}=\operatorname{tr}(M)/2=(s_{ij}w_i\cdot u_j+s_{ji}w_j\cdot u_i)/2.
$$

Changing to sum and difference coordinates preserves this trace. The edge estimate gives $F_{ij}≤h(\max(0,z_{ij}))$. Bound the argument by the average of the two absolute dot products. With $U=\sum u_i u_i^T$ and $W=\sum w_i w_i^T$,

$$
\sum_{i\ne j}(w_i\cdot u_j)^2=\operatorname{tr}(UW)
≤\operatorname{tr}((U+W)^2)/4≤n^2/2 .
$$

The first inequality uses the nonnegative trace of $(U-W)^2$. The second uses $U+W≤nI$ as a sum of plane projections with trace $2n$. Cauchy–Schwarz and concavity give $F≤h(\sqrt{n/(2(n-1))})$.

## A stronger four-vertex estimate

Set $T=(1+2h(1/\sqrt2))/3$. We show $F≤T$. If one edge scores at most $h(0)$, take a triangle avoiding that edge and bound the remaining two edges by one each. Then $F≤(h(0)+3h(\sqrt3/2)+2)/6<T$ by the [triangle optimum](SQUARE_SWAP.md#equality-and-the-information-budget).

Otherwise all edges exceed $h(0)$. In particular all $z_{ij}>0$, and only the upper interpolation endpoint can permit these scores. Put $n_i=u_i×w_i$ and $τ_{ij}=-s_{ij}s_{ji}$. The determinant of the rounded overlap equals $τ_{ij}n_i\cdot n_j$ since the components at the second vertex are swapped. The [reflection argument](SQUARE_SWAP.md#a-quantitative-test-of-plane-alignment) before taking the absolute determinant gives
$$
F_{ij}≤h(z_{ij})-(1-τ_{ij}n_i\cdot n_j)/32.
$$

If the $τ$ product on a triangle is negative, flip normal signs to make all three of its coefficients negative. The squared length of the three signed normals' sum is nonnegative, so the sum of the three penalties before division by 32 is at least $3/2$. The all-size estimate now gives $F≤h(\sqrt{2/3})-1/128<T$.

Otherwise all triangle products are positive. Flip the signs of $w_i$ and their leaf coefficients together to obtain $s_{ij}=-s_{ji}$, using vertex zero as the reference. Simultaneously switching row and column signs by $s_{ij}↦d_i d_j s_{ij}$ and multiplying both frame vectors at $i$ by $d_i$ preserves every $z_{ij}$. Make the first row positive. The three other vertices form a tournament, either cyclic or ordered.

For any selected edges let $A$ equal the resulting sign matrix on those edges and zero elsewhere. Then
$$
2\sum_{ij\text{ selected}}z_{ij}=\sum_{i,j} A_{ij} w_i\cdot u_j≤4‖A‖_{\rm op},
$$
where each edge on the left is counted once. Apply the matrix separately to each spatial coordinate and use Cauchy–Schwarz, with both lists of four unit vectors having norm two.

* For a cyclic tournament take all edges. Direct multiplication gives $AA^T=3I$, hence $F≤h(1/\sqrt3)<T$.
* In the ordered case number the vertices so the upper triangle is positive. Keep the edges 01, 12, 23 and 30. Then $AA^T=2I$. Their mean $z$ is at most $1/\sqrt2$. Apply concavity to these four edges and the trivial ceiling one to each diagonal to get $F≤T$.

The strict comparisons also follow from $T>0.974$ and the competing bounds below 0.970, by squaring the positive radicals.

## Realization and calibration

In one plane use center directions $iπ/n$. For an edge with centers at $u<v$ set $δ=(v-u-π/2)/2$. In the cue at $u$ put the other leaf at $v-δ$, and in the cue at $v$ put the leaf at $u+δ$. Alice uses the optimal signed sums on a Bell pair. Each averaged axis has length $\cos(δ/2)$ and their angle is $π/2+δ$, so $F_{ij}=\cos^2(δ/2)$. For four vertices four edges give $h(1/\sqrt2)$ and two give one. This attains $T$. The [five-vertex proof](SQUARE_TOURNAMENT.md) shows that the polygon is optimal at five vertices. The [six-vertex argument](SQUARE_HEXAGON.md) extends this to six. For larger graphs the polygon gives a lower bound. [In a common plane](SQUARE_HARMONICS.md) equal spacing is optimal at every size.

With $m=n(n-1)/2$ edges the [calibration quadratic form](SQUARE_THETA.md) has matrix $((n-2)I+J)/m$, where $J$ is all ones. Invert on the constant line and its orthogonal complement. Each diagonal of the inverse is $K_r^2=n(2n-3)/(4(n-2))$. Every four-vertex subset obeys the exact four-vertex bound since conditioning on that subset preserves uniform edge sampling and the cue law. Averaging over subsets gives $D≥\sqrt2(1-T)/4$ for all $n≥4$. Thus even the smallest $DK_r^2$ grows at least linearly. Holding the total weight fixed makes the fraction incident to any one vertex $2/n$. No edge is singled out as weak.

The [calculator](square_clique.py) and [tests](test_square_clique.py) check all 4,096 leaf sign assignments, the two matrix products, direct polygon scores and the inverse formula on small graphs. The geometric argument is written mathematics.
