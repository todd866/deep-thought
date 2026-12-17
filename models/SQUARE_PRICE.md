# The most valuable fourth reply

A [Bell-pair row](SQUARE_PLANE.md) has four possible words. Let $R_k$ be the best sum of three correlations when Alice can enable at most $k$ words, chosen before her measurement. Bob's three projective signs vary and his directions are fixed. **For every frame**

$$
R_4-R_3 ≤ \sqrt3-\sqrt{8/3}.
$$

Equality holds exactly at mutually orthogonal axes. This is where $R_4$ itself is smallest. With uniform columns the maximal gain in conditional win probability is the displayed difference divided by six, about 1.65 percentage points. This comparison reoptimizes the entire measurement after deleting a word.

## A bound for any finite cloud

For $n≥3$ points let $σ^2$ be the mean squared distance to their centroid, $R$ the smallest enclosing radius and $R_-$ the largest enclosing radius obtainable by keeping $n-1$ points, each retained set using its own smallest ball. Then

$$
R-R_- ≤ σ\left(1-\sqrt{1-1/(n-1)^2}\right).
$$

A regular simplex attains this. If $R=0$ or a proper subset already supports the ball, the result follows immediately. Otherwise translate the center to zero. All points have length $R$ and positive weights summing to one with weighted mean zero, by the [boundary argument](SQUARE_PLANE.md#from-replies-to-a-ball).

The points must be affinely independent, since otherwise perturbing the weights along an affine dependence until one vanishes preserves that representation. Work in their affine span and write their barycentric coordinate functions as $p_i+g_i\cdot x$. Put $d=\min_i p_i/‖g_i‖$. The closed radius-$d$ ball at zero lies in the simplex because all coordinates stay nonnegative. It touches a face at distance $d$. Express that contact point as a convex combination of the face vertices. Their variance with those weights is $R^2-d^2$, so $R_-^2≥R^2-d^2$.

Let $m$ be the centroid and $x_i$ the vertices. Evaluating each coordinate at its own vertex and at the centroid gives $g_i\cdot(x_i-m)=1-1/n$. Hence

$$
1=\sum_i p_i ≥ d\sum_i‖g_i‖ ≥ d(1-1/n)\sum_i 1/‖x_i-m‖ ≥ d(n-1)/σ.
$$

The last step compares harmonic and quadratic means. Since $R≥σ$ and $R-\sqrt{R^2-d^2}$ decreases in $R$ and increases in $d$, this proves the claim. In a regular simplex each face has its center at distance $R/(n-1)$ and the face radii attain the estimate. For the four sign targets $σ^2=3$ by uniform averaging. Equality requires $R=σ$, which [forces orthogonality](SQUARE_PLANE.md#a-universal-minimum), and orthogonality produces a regular tetrahedron.

## Two kinds of cost

For the [symmetric tilt](SQUARE_PLANE.md#tilt-the-three-directions-together) use squared base radius $B$ and squared height $H$. Then

$$
R_2^2=\max(3B,H+B)/4,\quad
R_3^2=\begin{cases}B&H≤2B,\\(H+B)^2/(4H+B)&H>2B.\end{cases}
$$

The longest edge gives the first formula. A side triangle has base length $\sqrt{3B}$ and altitude $\sqrt{H+B/4}$. Its enclosing circle uses the base diameter for $H≤B/2$, otherwise its circumradius is $(H+B)/\sqrt{4H+B}$. Compare with the base triangle to obtain the second formula. A fixed price per enabled word beyond two gives the maximum of $R_k-(k-2)\,\text{price}$ for $k=2,3,4$.

Charging only when the apex is actually written gives a different answer. Deduct $c≥0$ correlation units per apex occurrence, with all four words available. Set $D=\sqrt H-c$. For $D≤\sqrt B$ the optimum is $\sqrt B$ with no apex. Otherwise the net score is $(D^2+B)/(2D)$ with apex frequency $(1-B/D^2)/2$.

To see this, subtract a center at height $z$ from every target as in the ball proof. The net score is bounded by the larger of $\sqrt{B+z^2}$ and $|\sqrt H-z|-c$. At $z=0$ the base measurement suffices in the first case. In the second take $z=(D^2-B)/(2D)$. Both bounds agree. Use the upward unit vector for the apex and the normalized vectors from the center to the three base targets otherwise, splitting the remaining mass equally. The stated frequency cancels the vertical mean, giving a valid optimal measurement. At zero base radius with $D≤0$ a constant base reply suffices.

These are assumed payoff costs. No physical erasure energy is inferred. See [calculator](square_price.py) and [tests](test_square_price.py).

The [inverse bound](SQUARE_VOLUME.md) converts a certified gain into a lower bound on the volume spanned by the axes. It also gives a six-menu control for checking the three-word ceiling.
