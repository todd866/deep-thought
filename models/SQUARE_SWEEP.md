# A second phase lowers the cost of changing winding

How much does another oscillator help a pair of players change strategies? In the [one-round binary game](SQUARE_SLEW.md) let the shared reference be uniform on a $d$-torus. Write $p_i(x,s)$ for the probability of sending one on row $i$, at phase vector $x$ and transition stage $s$. Require joint continuity and, at every stage, an $L$-Lipschitz bound on each probability for the **maximum** of the circular distances in turns. No bound is placed on transition duration or on Bob's response table. We measure the largest mean loss at any stage, averaging over phase and independent uniform questions.

Consider perfect endpoints whose hexagon winding differs along one coordinate. At $L\ge24$ we obtain these bounds.

| Reference | Lower bound on peak loss for any such change | Attained peak for the example below |
|---|---:|---:|
| One phase | $1/(18L)$ | $5/(9L)$ |
| Two or more phases, finite or countably infinite | $1/(144L(L+1))$ | $32/(27L^2)$ |

The example changes winding from two to zero and keeps the message probability one half on every row throughout. Thus for these same endpoints the best peak cost scales as $1/L$ with one phase and $1/L^2$ with two or more, up to constant factors. Extra dimensions cannot improve the exponent under this metric. For $L=48$ the two-phase construction peaks at $1/1944$, below the one-phase lower bound $1/864$. These are loss probabilities, not powers or energies.

## The local cost is exact

At a phase point let $R=\max_i p_i-\min_i p_i$. The [weighted crossing bound](SquareAdvice.lean) applied to each bit gives loss at least $(1-R)/9$. The [fixed special-column plan](SQUARE_ADVICE.md#the-least-likely-row) attains this by targeting a least probable row separately for each bit. This allows discontinuous target choices at ties. Perfect endpoints lie on the hexagon $R=1$. On the complement of $R=0$, subtracting the minimum and dividing by the range retracts the triple onto that hexagon.

## A moving transition in two phases

Call the first coordinate $x$ and the second $y$. Set $a=b=L/2$. On the first $6/a$ turns of $x$, traverse the hexagon at speed $a$ starting at 001. The first endpoint does this in the [positive orientation](SQUARE_SLEW.md) and the second in reverse. On the rest of the turn both traverse one full positive circuit at speed $6/(1-6/a)\le a$. These are the same endpoints in all dimensions. Every circuit averages to $(1/2,1/2,1/2)$.

Mix the endpoints linearly with weight $t$ on the second endpoint. This keeps the average over $x$ fixed for each row. Write $q=\min(t,1-t)$. The mean loss on that slice is

$$F(t)=\frac{6q-2q^2}{9a}.$$

To check it, integrate the deficit $1-R$ on the first three edges in unit edge coordinates. The first and third contributions are $q/2$ each. On the middle edge the triple, up to permutation, is $(q,1-q,z)$ with $z$ running from zero to one. Splitting at $q$ and $1-q$ gives $2q-q^2$. The other three edges repeat the contributions by complementation. The common circuit has no deficit. In one phase setting $t=s$ for $0\le s\le1$ gives the first attained peak in the table.

In two phases set

$$t(y,s)=\min(1,\max(0,b(s-\operatorname{dist}(y,0)))),$$

with $s$ running from zero through $1/2+1/b$. At a fixed stage, variation in the first coordinate costs at most $a$ times its distance and variation in the second at most $b$ times its distance. Their sum gives the same $L$ bound as in one phase. For each $y$ the critical stage can now occur at a different time. Only the two moving transition intervals contribute loss. A complete pair of intervals occurs for $1/b\le s\le1/2$ and gives the peak

$$\frac{2}{b}\int_0^1 F(t)\,dt=\frac{8}{27ab}=\frac{32}{27L^2}.$$

The [implementation](square_sweep.py) integrates each linear piece by finding where two row probabilities exchange order. The [tests](test_square_sweep.py) check speed, privacy, winding, slice integrals and the peak with exact fractions.

## Why arbitrarily many phases cannot remove the cost

Let $x$ denote a coordinate whose endpoint winding changes, and $y$ all remaining coordinates. At either perfect endpoint the winding on $x$-circles is constant across $y$ by continuity. Let $w$ denote its initial value. At each stage define $m(y)=\min_x R(x,y)$ and label every slice with $m>0$ by its winding after retraction. That label is locally constant wherever $m>0$.

Assign a weight $\min(1,2m)$ to slices labelled $w$, and zero to every other slice, including $m=0$. This weight is continuous in stage and $y$, since it tends to zero at any possible change of label. Its mean goes from one to zero. Fix a stage with mean one half. Partition the spectator torus into three sets of masses $A,B,C$.

* $A$ has $m\ge1/2$ and label $w$.
* $B$ has $m<1/2$.
* $C$ has $m\ge1/2$ and a different label.

Then $A,C\le1/2$, so $AC\ge(1/2)(1/2-B)$ by expanding $(1/2-A)(1/2-C)\ge0$. The two good sets are separated by at least $1/(2L)$. Indeed, linearly interpolating two differently labelled slice rules must meet a diagonal triple for some $x$. At that point the endpoint difference vector has range equal to the sum of the two endpoint ranges, at least one. Its maximum absolute coordinate is therefore at least one half.

Choose independent uniform spectator points and join them by the straight shortest arc in every coordinate, using a common parameter from zero to one. At every fixed parameter the interpolated point is uniform by translation invariance. Speed in maximum distance is at most $1/2$, independently of dimension. If the endpoints belong to opposite good sets, the path must spend at least $1/L$ of its parameter in the separating set. Averaging gives

$$B\ge 2AC/L\ge (1/2-B)/L,\qquad B\ge 1/(2(L+1)).$$

Each separating slice has some point with deficit above one half. The range is $2L$-Lipschitz in $x$, so integrating the triangular deficit lower bound $(1/2-2L|x-x_0|)_+$ gives slice loss at least $1/(72L)$. Multiplication gives the stated dimension-independent lower bound. The one-phase argument instead forces a zero-range point and gives [the earlier bound](SQUARE_SLEW.md#a-change-of-winding-costs-coordination).

## Countably many oscillators

The same two bounds hold on a countable product of circles with independent uniform phases. Require joint continuity in the **product topology** and the same uniform Lipschitz bound for the **supremum** of the circular distances. These are separate requirements. The upper construction reads only two coordinates.

For the lower bound, compactness of the first circle makes the minimum over that circle continuous in all remaining parameters. Near a positive-minimum slice, joint continuity and compactness give uniform closeness of that whole circle of triples, so the retracted winding is locally constant as before. The separating sets are measurable. Draw the spectator endpoints independently from product measure and use the coordinatewise shortest arcs, breaking antipodal ties by a fixed displacement convention. Every finite collection of coordinates is independent uniform at a fixed path parameter, which determines the product law. The supremum speed is still at most one half. Thus the averaging and slice bounds are unchanged. This result needs no infinite-dimensional volume density or common period. It does require a changed winding on a specified coordinate circle.

The proof depends on uniform independent phases, continuous deformation, the specified metric and no additional shared randomness. The slope limit is spatial in phase, not a bound on the evolution rate in physical time. The bounds are written proofs. Their constants need not be sharp.

[Changing the metric](SQUARE_METRIC.md) shows when adding more spectator phases can drive the peak loss arbitrarily low.
