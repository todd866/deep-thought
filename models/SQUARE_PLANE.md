# When a third measurement direction costs a win

Consider a [one-pair](ONE_PAIR.md) row where all three Bob signs vary. Fix his three unit Bloch directions $b_j$, including any sign flips. Alice learns the row, never the column. Give her any qubit measurement with legal replies. Let $R$ denote her best sum of three correlations and $λ$ the smallest eigenvalue of the Gram matrix of the directions.

**Alice can reach two exactly when the directions lie in a common plane through zero**, including a common line. Quantitatively,

$$
4(1-λ/L^2) \le R^2 \le 4-λ,
$$

where $L$ is the sum of absolute coordinates of any Euclidean unit eigenvector for $λ$. In particular a score at least $2-ε$ with $0≤ε≤2$ implies $λ≤4ε-ε^2$. The average squared distance of the three axes to their best plane is $λ/3$ by minimizing the sum of squared projections onto a unit normal.

## From replies to a ball

For the four legal words put $w_s=\sum_j s_j b_j$. Alice's effect transposed into Bob's basis is $p_s(I+v_s\cdot σ)$ with $\sum p_s=1$, $\|v_s\|≤1$ and $\sum p_sv_s=0$. Conversely these conditions with nonnegative weights define a measurement on the Bell pair. The score is $\sum p_s w_s\cdot v_s$.

Thus $R$ is the radius of the smallest ball containing the four targets. Subtract any center from every target to bound the score by the largest distance. For the minimizing center choose convex weights on its boundary targets with that center as mean. Such weights exist since moving toward their convex hull would otherwise shrink the ball. Point each occupied $v_s$ from the center to its target with unit length. This attains the radius. Equivalently $R^2$ is the maximum target variance over all word laws. Every variance is bounded by the mean squared distance to the ball center and the boundary weights give equality.

## Upper and lower certificates

Write the Gram matrix as $λI+(1-λ)G$. For $λ<1$, $G$ is a positive semidefinite correlation matrix of rank at most two. For each fixed word law the target variance is linear in the Gram matrix. The identity contributes at most three since every target then has squared length three. The planar part contributes at most four by the [three-target disk argument](SQUARE_BACKWARD.md#a-sharper-three-target-estimate). This proves the upper estimate, including the identity case $λ=1$ separately.

For a unit eigenvector $a$, select a word $s$ with signs matching $a$ up to overall sign, choosing zero coordinates freely. Global negation flips parity, so this is always possible. Give probability $|a_j|/L$ to the word agreeing with $s$ only at $j$. Its target is $-w_s+2s_j b_j$. Relative to $-w_s$ the squared distances are four and the squared norm of their mean displacement is $4λ/L^2$. Subtraction gives the lower estimate. At zero eigenvalue an optimal measurement therefore needs at most three replies.

## What the extra reply buys

Two replies allow at most half the largest pairwise target distance, attained by measuring along that difference. Squared, this gives $2+2\max_{i<j}|b_i\cdot b_j|$. Three planar axes spaced at 120 degrees therefore give $R=2$ against a binary ceiling of $\sqrt3$. Three mutually orthogonal axes give $R=\sqrt3$ by uniform weights. The four targets then form a regular tetrahedron and all four replies are necessary because the unique barycentric coordinates of its center are uniform.

These scores concern one row. The remaining rows constrain which changes help the whole game. [Exact rational tests](test_square_plane.py) check the certificates, including a nonplanar family. The proof here is written mathematics.

## Tilt the three directions together

Take equal pairwise inner products $r$ between −1/2 and 1. This is a planar trine tilted toward a common normal by an angle $θ$ with $r=(3\sin^2θ-1)/2$. Up to parity reversal the targets are the sum of the three directions and the three words with two minus signs. The latter form an equilateral base of squared radius $B=8(1-r)/3$. The apex has squared height $H=16(1+2r)/3$ above the base center. These follow by subtracting the base mean, which is minus one third of the apex vector.

At fixed apex probability $q$ symmetry makes equal base probabilities optimal, since this minimizes the transverse component of the mean while preserving the second moment. Thus

$$
R^2=\max_{0≤q≤1}(1-q)(B+qH)
=\begin{cases}
B & r≤-1/5,\\
(B+H)^2/(4H) & r>-1/5.
\end{cases}
$$

The maximizing apex weight is zero up to the transition and $(H-B)/(2H)$ thereafter. For $-1/2<r<1$ affine independence gives uniqueness. The fourth reply becomes necessary precisely for $-1/5<r<1$, beginning just above $\sin^2θ=1/5$. At $r=1$ the base collapses to one point and a binary measurement suffices again. The squared score on the second branch simplifies to $3(1+r)^2/(1+2r)$, minimized at the orthogonal frame. The number of necessary replies goes up while coordination is still getting worse.

## A universal minimum

Uniform words have zero mean and variance three for every frame. Equality $R^2=3$ requires the ball center to be zero, because the uniform mean squared distance to a center $x$ is $3+‖x‖^2$. All four squared target lengths must then equal three. Expanding and averaging against each sign product $s_i s_j$ isolates twice the corresponding pairwise inner product, so all three vanish. The orthogonal frame is the unique minimizing geometry up to rotation and reflection.

[Pricing the fourth reply](SQUARE_PRICE.md) gives a sharp bound for any frame and separates a fixed charge for enabling a word from a fee each time it occurs.

[Lean](SquarePlane.lean) checks the tilt threshold, the scalar optimum on the base branch, feasibility and strict optimality of the interior stationary point and the orthogonal polynomial identity. The reduction from qubit effects and the geometric proof remain written arguments.
