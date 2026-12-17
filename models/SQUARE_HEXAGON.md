# Six vertices and one missing edge

In the [complete private cue game](SQUARE_CLIQUE.md) on six vertices the exact win rate is **84.16705%** rounded to five decimal places. Center lines spaced 30° apart attain it. We allow Bob a different plane for each cue. The comparison is for a uniform distribution on the fifteen pairs.

Keep the [normalized score and notation](SQUARE_TOURNAMENT.md). The target is
$$
T=(2h(1/2)+2h(\sqrt3/2)+1)/5>0.96639.
$$
Call an edge low if its normalized score is at most $h(0)$. On every other edge we have $z_{ij}>0$ and
$$
F_{ij}≤h(z_{ij})-L_{ij}/32,\qquad
L_{ij}=1-τ_{ij}n_i\cdot n_j
$$
by the [reflection estimate](SQUARE_CLIQUE.md#a-stronger-four-vertex-estimate). For any subset of $m$ non-low edges their summed $h$ values are at most $m h(3/\sqrt m)$ when $m≥9$, since the sum of squared directed overlaps on the whole graph is at most 18. A triangle with negative orientation product costs at least $3/2$ in summed $L$.

## A bound independent of the signs

Every real skew matrix $S$ of order $n$ with entries bounded by one in magnitude satisfies $‖S‖_{\rm op}≤\cot(π/(2n))$. To see this, take a complex unit vector maximizing the Rayleigh quotient of $iS$. Switch individual coordinates by signs and permute them, transforming the matrix accordingly, so all phases lie in increasing order in $[0,π)$. Zero entries can be placed anywhere. In the expansion of the quotient each coefficient of an upper-triangular entry now has the same weak sign, since the phase differences lie in $[0,π]$. Replacing those entries by the same maximizing sign can only increase the quotient. The all-ordered matrix has norm $\cot(π/(2n))$ by the [unweighted odd Fourier modes](SQUARE_TOURNAMENT.md#ordered-signs-at-arbitrary-size). The eigenvalues of $iS$ occur in opposite pairs, so the largest gives the required norm.

## Exclude low edges

Two or more low edges give mean at most $(2h(0)+13h(3/\sqrt{13}))/15<T$. Here the estimate on the other thirteen uses the absolute directed overlaps, so allows further low edges.

With exactly one low edge a mean at least $T$ leaves less than $0.057$ total $L$ on the other fourteen, by $32(h(0)+14h(3/\sqrt{14})-15T)$. Thus those edges contain no negative triangle. They admit a skew sign assignment by switching relative to a vertex outside the missing pair, which sees every other vertex. Put zero in the missing positions. The matrix estimate gives $2\sum z_{ij}≤6(2+\sqrt3)$ over those fourteen edges. Hence the mean is at most
$$
(h(0)+14h(3(2+\sqrt3)/14))/15 < 0.96626 < T.
$$

## Exclude orientation conflicts

With no low edges, a mean at least $T$ gives $\sum L≤32(15h(\sqrt{3/5})-15T)<2.21$. Each edge belongs to four triangles. Thus fewer than six triangles have negative orientation product. Some vertex belongs to at most two such triangles by averaging. Switch normal signs to make its incident orientation signs positive. Every remaining negative edge corresponds to one bad triangle through this vertex. Two negative edges produce either six or eight bad triangles, depending on whether they meet. This leaves at most one negative edge.

Suppose that edge is 01 and write $t=n_0\cdot n_1$ after switching. Each other vertex contributes at least $2-\sqrt{2+2t}≥(1-t)/2$ from its two links to 0 and 1. Including the negative edge gives total $L≥1+t+2(1-t)$, so $t>0.79$. For edge 01 the rounded overlap matrix has determinant $-t$. Its reflection mass is $(1+t)/2$ by the [two-plane decomposition](SQUARE_SWAP.md#a-quantitative-test-of-plane-alignment). Since reflections have trace zero, $z_{01}≤(1-t)/2<0.105$. Its score is at most $h(0.105)-1.79/32<h(0)$, a contradiction.

## Exclude the remaining unordered cases

We now have a skew sign matrix with all rounded overlaps positive. Switch the first row positive. Any unordered tournament contains a directed triangle away from the first vertex, giving a principal minor of order four equal to nine. The other fourteen such minors are at least one each. Write the three paired squared singular values as $x≥y≥z≥0$, taking one per pair. As in the [five-vertex calculation](SQUARE_TOURNAMENT.md#eliminate-exceptional-signs-at-five-vertices),
$$
x+y+z=15,\qquad 23≤xy+xz+yz≤x(15-x)+(15-x)^2/4 .
$$
Hence $x<40/3$ and the normalized mean is at most $h(\sqrt{40/3}/5)<T$. Only the ordered case remains, already bounded by $T$ by the weighted Fourier argument. The polygon attains the bound.

[Lean](SquareHexagon.lean) checks six scalar inequalities for the orientation and spectral exclusions. [Rational interval tests](test_square_hexagon.py) verify the strict score comparisons and enumerate all 1,024 orientation patterns after switching. The frame reduction and spectral arguments are written mathematics.
