# The best fixed ten-tick experiment

For the [three reversible rules](PHASE_SIGN.md), with arbitrary start, unknown constant phase offset, exact predetermined pulses and one reading per tick, **some ten-tick schedule guarantees identification if and only if the reading error bound is strictly below 2/99 turn**. Errors may vary adversarially. Commands can be chosen freely on the circle. Adaptive protocols and errors in the commanded pulses are outside this result.

Use zero except on ticks 7, 8 and 9. The three pulses in order are

$$\frac{1}{1782}(336,501,244).$$

The guarantee reaches about 7.27 degrees of reading error, compared with 6.92 degrees for the [earlier schedule](PHASE_TEN.md). Neither endpoint is included. Combined with the [nine-tick bound](PHASE_WINDOWS.md), the shortest fixed deadline is ten whenever $1/72\le\eta<2/99$. All three nonzero pulses here are positive. A reversal was useful in the earlier design, but is unnecessary for attaining this optimum.

## The geometry seen by a pair of rules

Let $x,y,z$ be the fractional parts of three times the pulses on ticks 7, 8 and 9. Apply the [residual identities](PHASE_WINDOWS.md#residual-identities) in consecutive windows. The weighted sensor error coefficients for the left rule are the rows below. The right rule has their negatives. For each pair form a matrix $W$ by placing one copy of the row on each consecutive shift in ten columns, padding with zeros.

| Pair | Row | Number of shifts | Target modulo one |
|---|---|---:|---|
| A,B | 1, 2, 0, 1, −2, −3, 2, −2, 1 | 2 | $(-x,-y)$ |
| A,C | 1, 2, 3, 1, −2, −3, −4, 1, 1 | 2 | $(-y,-z)$ |
| B,C | 1, 3, 3, 1, −4, −1, −2, −1 | 3 | $(x,y,z)$ |

The rows eliminate the unknown offset. If the two explanations have errors $e_L,e_R$, the target must be $W(e_L-e_R)$ modulo one. Thus a pair can collide only inside the projection of the box $[-2\eta,2\eta]^{10}$, a zonotope, translated by integer vectors. Each row has absolute sum at most 18. At the proposed threshold even the largest projected coordinate has magnitude at most $72/99<1$. For target coordinates in $[0,1]$, only the lifts obtained by subtracting zero or one need testing, with a global sign change for the first two pairs. This gives 4, 4 and 8 cases.

## Why the proposed schedule works

For any integer normal $n$ and real lift $t$, a collision would imply

$$|n\cdot t|\le 2\eta\sum_j |(n^\top W)_j|.$$

At $(x,y,z)=(336,501,244)/594$, [PhaseOptimal](PhaseOptimal.lean) checks that each of the 16 lift cases admits a nonzero denominator and a ratio of at least $24/594=4/99$. All three integer searches reduce in the Lean kernel without axioms. The sign of the entire target is immaterial because of the absolute value.

[The decoder](phase_cover.py) filters each individual explanation by these directional bounds at radius $\eta$. Each true projection has magnitude at most $18\eta<1/2$, so its centered representative is unambiguous. The decoder includes normals perpendicular to columns in two dimensions and to column pairs in three. Those directions describe the facets of a full-dimensional sum of segments, since a maximizing face is spanned by the generators perpendicular to its normal. If two rules survived, their sum would pass the corresponding pair test at radius $2\eta$. Below $4/99$ for that radius, the separating inequalities rule this out.

## Why no schedule can improve the bound

The [exact partition check](phase_cover_check.py) covers the closed unit cube of $x,y,z$ by 67 convex cells. Each cell is assigned a pair and one integer shift. The calculation starts with the cube and cuts by rational half-spaces. It keeps both closed halves of every strict cut. For each half it recomputes vertices by intersecting all independent triples of bounding planes and retaining points satisfying every inequality. A linear inequality holding at all vertices holds throughout the cell. Lower-dimensional boundaries are included in the adjacent closed pieces.

At every accepted vertex the checker constructs a difference vector bounded by $4/99$ and checks the **real** equation $W(e_L-e_R)=t$, keeping the same lift throughout that cell. It also replays both physical histories, with 293 distinct vertex, pair and shift cases. Convex interpolation of the error vectors preserves the box bound and real equation throughout each cell. Directly interpolating wrapped readings would be invalid. The checker fails if any cell remains uncovered. Its vertex enumeration is independent of the edge-based search in [phase_cover.py](phase_cover.py).

It remains to show that the projected errors suffice to produce a common record, including for arbitrary commands outside ticks 7 through 9. Split the difference into opposite halves. Let $u,v$ be the six residuals of the two error lists with zero commands. Use zero offsets. Construct readings satisfying all six left residual equations $R_L=u$ and the first few right equations as follows.

* For A,B set $3y_{t-2}=v_t-u_t$ for ticks 5 through 8. This specifies four consecutive readings up to thirds.
* For A,C do the same with $3y_{t-1}$.
* For B,C fix $y_3=0$ and solve $3(y_{t-1}-y_{t-2})=v_t-u_t$ successively for ticks 5 through 7.

In each case extend the four readings backward and forward using the left recurrence and the actual commands. This is possible because its oldest coefficient is one. In each consecutive window the weighted sum of residual defects vanishes by the target equation. The left defects are already zero. The last right weight is either 1 or −1, so each remaining right defect vanishes in turn. Subtract each rule's reading errors and invert its first four shifts. These two starts realize the same ten readings. This proves the converse at equality and above.

[Tests](test_phase_cover.py) check the cube cover, exercise all three pairs at the optimum, and replay arbitrary full pulse schedules. The universal cover is an exact Python computation. The lift and interpolation arguments are analytical. The Lean certificates cover the finite separating inequalities for the displayed schedule.

[One feedback bit](PHASE_ADAPTIVE.md) strictly improves the ten-tick threshold when the ninth command can use the first six readings.
