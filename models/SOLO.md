# The classical bit left by a quantum measurement

One intact Bell pair and one intact Bell pair **plus a shared classical bit** give different answers to a constrained version of the magic square. Require each player to give every legal triple with probability one quarter for every question.

| Available resource | Win probability with uniform individual replies |
|---|---:|
| One Bell pair, independent private randomness only | Exactly 2/3 |
| One Bell pair and one independent shared fair bit | 95.53% attainable |
| Two Bell pairs | 100% attainable |

The first line permits general local measurements. All three assume no communication, no postselection and questions independent of the preparation. The middle line's upper bound uses the [two-sided proof draft](QUBIT.md). Its construction and the first line stand independently of that draft's upper bound.

## Why the single pair stops at two thirds

Use the Bell trace formula and absorb the transpose on Alice's side. A local effect for each legal triple has the form $I/4+v_s\cdot\sigma$ with $\|v_s\|\le1/4$. The coefficient $1/4$ is fixed by the uniformity requirement. The three sign observables have zero scalar part. Their vectors $u_j=\sum_s s_jv_s$ satisfy

$$
\sum_j\|u_j\|^2=4\sum_s\|v_s\|^2\le1.
$$

This is the four-sign orthogonality identity with $\sum_s v_s=0$. Summing over all six questions gives a total squared norm at most six. Each cell contributes a dot product, bounded by half the sum of its two squared norms. Total correlation is at most three and the win rate is at most $(9+3)/18=2/3$. Private randomness is absorbed into the effects. Averaging over a shared seed before multiplying the local effects would lose their correlations.

To attain 2/3, both measure the Bell pair in the same computational basis. Put the shared outcome on the diagonal of the requested line, toss an independent private coin for the next position cyclically, and complete the parity. The three diagonal cells always agree. All six others match half the time. Each complete answer is uniform.

## Why one more bit suffices

Run the [six-cell strategy](REPLAN.md) with the intact pair. Its three certain cells are $j=i+1$ modulo three. Before the questions the players also share one fair bit, independent of that pair. If it is one, flip the signs on the diagonal and on those three certain cells. Otherwise change nothing.

Every line has two flips and the two players flip their intersection together. Every score is preserved. Each line originally had one fixed sign and two possible answers. The shared bit toggles that fixed sign, giving two disjoint pairs of replies. The local Bell outcome is fair, so all four legal answers are equally likely.

The balanced one-bit copy in the [record experiment](SQUARE.md) supplies precisely these two resources. If the players can read the matching classical labels locally, they can use that shared bit. If the labels are removed on both sides, the intact Bell pair remains. The optimum with uniform replies then falls to 2/3. The number of surviving Bell pairs is unchanged.

## How much shared randomness?

Conditional on the equality case of the two-sided argument, a countable independent shared seed needs at least one bit of Shannon entropy to attain the optimum with uniform replies. Any seed of positive weight must itself yield an optimal plan. No deterministic line can occur in such a plan, since that would preclude the six-cycle. After deterministic components are peeled off, equality forces every line's minority weight to vanish. Thus conditional on the seed each line has at most two possible replies. A seed of weight above one half would put more than a quarter on some reply. Hence every weight is at most one half, which gives the entropy bound. The fair mask meets it.

This conclusion is about the distribution before conditioning on the seed. Requiring uniformity separately for every seed would restore the 2/3 ceiling. The first bound uses the vector coordinates checked in [SquareLine](SquareLine.lean). The [tests](test_square_solo.py) compute the full joint answer laws for both explicit constructions and check all nine question pairs.

[Noisy labels](NOISY_LABELS.md) allow the two copies to disagree. With the same individual reply laws, retuning Bob's axes keeps the six-cycle above 8/9 up to an exclusive disagreement threshold of 11/102. The proposed converse remains under review.

[SquareSolo](SquareSolo.lean) checks the energy estimate for four effect vectors of norm at most one quarter and the 2/3 bound assuming those line energy budgets. It also checks the mask's parity, agreement preservation and injectivity on local bit pairs. The Bell trace formula, probabilistic interpretation of the bits and reduction to these coordinates remain external assumptions.
