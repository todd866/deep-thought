# Extra replies on one side leave both transitions unchanged

In the [two-direction game](SQUARE_AZIMUTH.md) give **either player** all four legal replies on every question. Keep the other player at two replies per question, after conditioning on shared coins. The simultaneous measurement rules stay fixed. The optimal probability remains

$$\max\{8/9,(7+\sqrt2 c)/9,(12+3\sqrt3 c)/18\}.$$

An improvement requires at least one question on each side with three or more possible replies in the same component of the shared random plan. A measurement can have many raw outcomes while still producing only two final replies.

## Reduce the layout

Call the restricted lines columns. The argument uses only which signs agree, so the players can be interchanged. Score by the sum of nine correlations, with win probability (9+sum)/18. The target sum is piecewise linear. Every fixed plan gives an affine sum in c. It suffices to check 0, the two transition points and 1. At zero the preparation is separable.

Each restricted column has zero or two varying signs. If a row has a fixed target, force that match by flipping it and one other answer sign whenever needed. This gains a match and costs at most one. The row now needs only two replies. If two targets are fixed, always match both, forcing the last sign. This deterministic row weakly dominates every other legal reply pointwise.

If a row sees three varying signs then all columns vary twice. The row counts are 1,2,3 or 0,3,3 up to permutation. In the first case make the one-variable row deterministic as above. Fix its variable column entry to match and adjust the other varying entry of that column to maintain parity. This also gains at least as much as it costs. Every row now faces at least one fixed entry and reduces to two replies.

Only 0,3,3 remains. If the fixed row cannot match its targets it costs a full disagreement. Otherwise give it three points. The two remaining rows face the same three binary observables up to signs. Absorb the signs into the replies so that the two rows now require opposite products. This follows by multiplying the column parities and cancelling the fixed row. The combined score of the two rows must be at most twice

$$L=\max(2,1+\sqrt2 c,3\sqrt3 c/2).$$

## A row with three variable targets

Use the [coordinate body](SQUARE_AZIMUTH.md#the-coordinate-body) and linearity to take each target at a generator. An I axis is a constant, already handled. The choices left are Z axes and curve points with amplitude t, diagonal coordinates ±p,±p where p=(1−t²)/2, and a transverse vector of length t.

Sample the unrestricted player's first effect by normalized trace. Denote its Z coordinate by z and its two transverse coordinates by a vector of length at most √(1−z²). The spectator reading has an independent normalized coordinate v in [−1,1] of mean zero. The maximum over legal answers of the conditional score is convex in v. Replace v by fair endpoints for an upper bound. For Bob these endpoints are the product of the three X readings. The remaining individual readings add no other coordinate. For Alice they represent the YY spectator. This is why the argument works in either orientation.

Write dⱼ for the diagonal part of each target evaluated at z, so |dⱼ| is |z| for an axis and pⱼ(1±z) for a curve. The optimal endpoint replies either coincide or differ at two positions. Coincidence gives at most ∑|dⱼ|. If they differ except at j, the score is at most

$$|d_j|+c(t_k+t_l)\sqrt{1-z²},$$

with zero amplitude for an axis. These bounds apply before averaging over z, whose mean is zero.

## Axes

With at least two Z targets, relabel so both are +Z. In a row of required product η, if Alice's corresponding signs agree the third sign is η. The score operator for that answer is bounded above by 2I+ηB with B the third target operator. If the signs disagree the operator is −ηB, also bounded by 2I+ηB since B is a contraction. The signed B terms cancel between the two rows. Here the operator representing a curve is the sum of its scalar, Z and c-scaled transverse Pauli components. Its norm is at most p+√(p²+t²)=1.

For one Z and two curve amplitudes t,u put T=t²+u². If T≥1 the coincident bound is at most 1+2−T ≤ 2. With Z fixed between the two replies the differing bound is at most √(1+4c²). With a curve fixed it is at most 1+c. These bounds are at most L at the three positive checkpoints.

For T≤1 the coincident bound is convex in z. At one endpoint it is at most 3−T. At the other it is at most 2, since each curve contributes at just one endpoint and at most one there individually. Thus a line 2+βz with |β|=1−T dominates it. Subtract βz from the differing bound. When Z is fixed this gives at most √((2−T)²+2T) ≤ 2. When a curve is fixed it gives at most 1/2+√((3/2−T)²+T) ≤ 2. Averaging removes the slope.

## Three curve targets

For one curve target any binary cell response gives correlation at most √(p²+c²t²) ≤ c at the positive checkpoints. The first inequality is the normalized trace norm bound, using the two opposite eigenvalues of the traceless part with equal multiplicities. The second follows from c≥1/2.

For small t use the sharper [support formula](SQUARE_GOLD.md#why-these-measurements-suffice-for-the-optimum) with A=1−t² and H=ct. Choose a cutoff h for which ch ≤ 1−h². For t≤h the bound is

$$g(t²)=(1-t²)/2+c²t²/[2(1-t²)].$$

It is convex as a function of t². Thus if any amplitude is small the row contributes at most max(1/2,g(h²))+2c. Otherwise every p is at most P=(1−h²)/2. Coincident replies give at most 6P and differing replies at most P+√(P²+4c²).

| Checkpoint | h | Lower bound on L | Upper bound on c |
|---|---:|---:|---:|
| 1/√2 | 0.60 | 2 | 0.708 |
| 2/(3√3−2√2) | 0.55 | 1+1.4142 × 0.8446 | 0.845 |
| 1 | 0.55 | 3 × 1.73205 / 2 | 1 |

The [rational certificate](square_asymmetric.py) checks all three bounds against L, using c²=1/2 exactly in the first row. [Tests](test_square_asymmetric.py) include the 64 column patterns, leaf replacement, axis estimates and a deliberately insufficient middle cutoff. The general reduction is a written proof. Both players using expanded menus simultaneously remains open.

[Conditioning on first outcomes](SQUARE_LIFT.md) handles all four replies on both sides and distinguishes the two directions of classical feedback.
