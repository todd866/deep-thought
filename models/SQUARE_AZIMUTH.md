# A second phase direction changes the optimal cycle

Take the [four-pair preparation](SQUARE_GOLD.md) with full sign moment c in [0,1] and zero proper nonempty moments. Alice measures blocks 12 and 34 independently. Bob measures site 1 and reads X at sites 2,3,4. Allow complex finite-outcome measurements on both sides and arbitrary processing into **at most two legal replies per question**. Shared classical coins independent of the questions are free. There is no communication or feedback between blocks.

The optimal uniform magic-square win probability is

$$\max\{8/9,\ (7+\sqrt2 c)/9,\ (12+3\sqrt3 c)/18\}.$$

| Full sign moment | Optimal plan |
|---|---|
| 0 to 0.70710678… | Classical |
| 0.70710678… to 0.84469258… | Four-cell cycle |
| 0.84469258… to 1 | Six-cell cycle |

The breakpoints are 1/√2 and 2/(3√3−2√2), with ties at the boundaries. The full-correlation score is about 95.53%. The reciprocal golden ratio from the [one-direction calculation](SQUARE_GOLD.md) no longer optimizes the four-cell score. More than two final replies or changing the three spectator measurements are outside this result.

## Which phase direction is added?

Write I,Z for identity and the first-site Z. Bob's two transverse observables are XXXX and YXXX, Alice's are YYYY and XYYY. The [pair expansion](SQUARE_CONJUGATE.md) gives matching correlation weights 1,1,c,c and zero cross terms. No other coordinates contribute because Bob's last three sites use only I or X. Same-party transverse strings anticommute. Any unit combination can be measured as a rotation on the first block or site followed by multiplication by the separate spectator reading.

If Bob's first-site effects are real, the YXXX coordinate disappears. If Alice's first block has only real effects, the XYYY coordinate disappears because XY is imaginary on that block. Giving Alice complex control only on block 34 cannot restore it. Giving Alice complex control on block 12 and Bob on site 1 suffices. These are restrictions in specified local bases.

## Why arbitrary reply pairs reduce to cycles

Fix the classical coins. On each question two distinct legal triples differ in exactly two cells. Join a row to a column if both players can vary that intersection. Each vertex has degree at most two. Every path admits a shared classical simulation of the relevant pair laws. Sample one end and use each edge's conditional law to generate the next bit. Consistent vertex marginals follow from no communication in this quantum model. A cell with only one variable end needs only that marginal.

A cycle therefore is necessary to improve on 8/9. It must have length n=4 or 6, with room for at most one cycle. The two changing cells exhaust each cycle vertex, so other cells depend only on constants and the remaining paths. If the cycle's required edge signs multiply to +1, a deterministic assignment can satisfy them all. Together with the path simulation this is bounded by classical play. Otherwise move all minus signs to a single closing edge by relabelling local bits. Each outside cell contributes at most one to the sum of correlations.

## The coordinate body

For each variable line the binary observable has coordinates in the convex hull of the signed I and Z axes and

$$(±p(t),±p(t),t\mathbf n),\qquad p(t)=(1-t²)/2,\quad 0≤t≤1,\quad |\mathbf n|=1.$$

Here the two signs are independent. The [support proof](SQUARE_GOLD.md#why-these-measurements-suffice-for-the-optimum) applies in every transverse direction. For any linear objective rotate its transverse coefficient onto one axis. The rotated observable on the first block anticommutes with Z and squares to I. The independent spectator sign still has mean zero. Thus the same upper bound applies and all the rotated generators are attained. Linearity in each question separately lets us bound the cycle on these generators.

## Cycles containing an axis

Count loss as one minus signed edge correlation. A cycle containing an axis loses at least two. Here are the details.

* An edge between different axes loses one. A wrong sign between equal axes loses two. A boundary edge between an axis and a curve point contributes at most p(t) ≤ 1/2. Thus two or more runs of curve points already cost two, as does one run with a change of axis elsewhere. A pure axis cycle costs at least two by sign frustration or two changes of axis.
* For a single run the outside axes may therefore be assumed identical with satisfied internal signs. One curve vertex has cancelling boundary terms. For two vertices with amplitudes t,u and p=p(t), q=p(u), the three-edge score is at most max(p+q,|p−q|+2pq)+tu. Indeed if both boundaries have positive signs the shared axis term on the middle edge has negative sign, cancelling at best against the other diagonal coordinate. Otherwise the boundaries sum to at most |p−q|. In either case the bound is at most p+q+tu ≤ 1.
* For at least three vertices, each boundary edge and the next edge together contribute at most p+2pq+tu ≤ 1. The slack is [(t−u)²+t²(1−u²)]/2. These two edge pairs are disjoint even for three vertices, giving loss at least two.

## Cycles entirely on the curve

The two diagonal coordinates on an edge contribute at most 2pq ≤ (p+q)/2. Summing gives at most (n−∑tⱼ²)/2. Write vⱼ=tⱼ nⱼ for the transverse vectors. With vₙ=−v₀ the sum of consecutive dot products is at most cos(π/n)∑tⱼ². Indeed the shift with a sign on wraparound is orthogonal, with eigenvalues the nth roots of −1. Its symmetric part has largest eigenvalue cos(π/n). Apply this separately to each coordinate.

The cycle sum is thus at most max(n/2,n c cos(π/n)). Including the axis case gives max(n−2,n c cos(π/n)). Equally spaced unit transverse settings at angles jπ/n attain the second term, using the [four- and six-cell reply tables](REPLAN.md). Classical play attains the first. Adding the outside cells and normalizing proves the formula.

[Tests](test_square_azimuth.py) enumerate the 4,096 variable-cell layouts, check the two boundary inequalities on a rational grid, and compare the cycle predictions with [direct complement amplitudes](square_azimuth.py). The upper bound is a written proof.

[Allowing one player all four replies](SQUARE_ASYMMETRIC.md) leaves both transition points unchanged.
