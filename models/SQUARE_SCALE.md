# What survives a change of scale?

Take the [product games](SQUARE_PRODUCT.md) with $d$ disconnected blocks. Write $R_r$ for the clique complex on vulnerable histories at Hamming radius $r$. A class survives from $a$ to $b$ when its image under inclusion is nonzero. Counts at separate radii cannot determine that image.

**For every pair of integers $0\le a<b$, in every degree, the inclusion image is isomorphic to the image for the ordinary binary $d$-cube from radius $\lfloor a/2\rfloor$ to $\lfloor b/2\rfloor$.** The cube records only which component was chosen in each disconnected block. This statement is about the map between two scales. The full complexes at one scale can have very different homology.

For three disconnected blocks, direct mod-two elimination gives

| Degree | Rank at radius 2 | Rank surviving to 3 | Rank at radius 3 |
|---|---:|---:|---:|
| 1 | 41 | 5 | 5 |
| 3 | 8 | 0 | 12 |

All twelve third-degree classes at radius three are new. Only five of the 41 loops persist. The [implementation](square_scale.py) uses the rank of the later boundary matrix projected outside the earlier chain space. Subtracting that rank from the full boundary rank counts later boundaries supported entirely on earlier simplices. Subtract this intersection dimension from the earlier cycle dimension to obtain the image rank.

## Fold each tree one edge at a time

Use the forest factors of the [radius-two argument](SQUARE_COUNT.md). Each square contributes two binary intervals. Each path contributes a tree. Each disconnected block contributes a tree and one isolated point. Within each factor the metric is truncated at two, including distance two across components. The full distance is the sum.

In a single factor send one leaf to its neighbor and fix everything else. This cannot increase distance since every remaining unit edge stays an edge or collapses. No other distance in that factor exceeds two. Repeat on the remaining forests until each component has a single representative. Apply moves to one factor at a time. Every cumulative map is nonexpanding, and consecutive maps move each original point by at most one.

For consecutive maps $f,g$ and any $x,y$ with distance at most $a$,

$$D(fx,gy)\le D(fx,fy)+D(fy,gy)\le a+1\le b.$$

Thus the two images of any simplex together span a simplex in $R_b$. Linear interpolation inside it gives a homotopy. The inclusion from $a$ to $b$ is therefore homotopic to folding onto the component representatives before including. Distinct component choices cost exactly two per differing block, so these representatives carry the binary cube metric multiplied by two.

Projection onto component choices is surjective on homology at the source, since the representatives give a section. Including the representatives is injective at the target by the same retraction. The middle map is the claimed cube inclusion. These two splittings identify its image exactly.

In the ordinary binary cube, collapsing a coordinate at a time gives the same argument with a single final point. This agrees with the [known hypercube inclusion theorem](https://link.springer.com/article/10.1007/s40840-024-01663-x). In positive degree, the product image vanishes unless $a$ is even and $b=a+1$. In that case its rank is the Betti number of the component cube at $a/2$. Consequently positive-degree intervals have length one or two. This does not bound their degree.

## Complete loop lifetimes

For $m>0$ blocks let $s,p,d$ count squares, paths and disconnected blocks. Intervals include the left endpoint and exclude the right. Set $h=d2^{d-1}-2^d+1$, taking $h=0$ at $d=0$.

| Interval | Multiplicity |
|---|---:|
| $[1,2)$ | $(4s+3p+2d)4^{m-1}-4^m+2^d$ |
| $[2,3)$ | $d4^{m-1}-2^d+1-h$ |
| $[2,4)$ | $h$ |

At one use edges minus vertices plus components. At two use the [full count](SQUARE_COUNT.md). At three the surviving cube graph has cycle rank $h$. No extra loops are born there. Indeed every edge of length at least three can be replaced at its own scale by a path of single-factor changes of length at most two apiece. Each intermediate vertex is within the original edge length of the initial vertex, giving a fan of triangles. Thus all loops from radius three onward come from radius two. At four none remain.

## Where the twelve new classes come from

Select $k\ge2$ independent binary choices. A square supplies either coordinate or both, a path one of its three edges, and a disconnected block either one of its two edges or the jump between components. A jump has weight two, every edge weight one. Let $W$ be the total weight and $u$ the smallest weight.

The selected binary corners have the weighted Hamming metric. At radii $W-u$ through $W-1$ only opposite pairs are missing. The [cross-polytope argument](SQUARE_PRODUCT.md#why-the-high-dimensional-cycles-survive-the-other-vertices) gives a class in degree $2^{k-1}-1$. To project onto a jump read the component bit. To project onto a tree edge cut that edge. Assign an isolated point the same label as the tree endpoint chosen for the jump. This makes the edge projection constant on the jump. Each projection is nonexpanding with its stated weight.

The projections distinguish the selected classes. A different selection of the same degree loses at least one projected coordinate, so its image lies in a simplex at radius $W-u$ or later for the detecting projection. Earlier scales miss at least one top facet of the detecting sphere. All selected cubes fill at $W$. Thus each choice contributes an independent interval $[W-u,W)$. These are lower bounds on multiplicity.

For three disconnected blocks, choosing one jump and two edges gives $3\cdot2\cdot2=12$ intervals $[3,4)$ in degree three. Three jumps give a degree-three interval $[4,6)$. The [tests](test_square_scale.py) also compare the inclusion formula against direct matrices for all two-block mixtures in degrees one to three at every distinct pair of positive radii through four. The all-degree fold is a written proof.

[Observation time](SQUARE_TIME.md) gives a different comparison. At fixed radius, a longer record projects onto an earlier one. Two equal forecasts can agree on nine earlier loops yet allow nine versus six of them to lift.

[Lean](SquareFold.lean) checks the mixed distance inequality, integer radius scaling and inverse maps on images conditional on the stated factorisation. The homotopy and passage to homology are written arguments above.
