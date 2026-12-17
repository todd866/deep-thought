# Removing the two-batch logarithm at high precision

Under the [fresh trial assumptions](SQUARE_SHOTS.md), two batches suffice for $O(n^{4/3}/δ^2)$ trials. Thus the order is **sharp when $δ≤n^{-1/6}$**, where the hidden-sign lower bound has that order. The method spends its first batch locating enough useful references. It can tolerate many inaccurate preliminary distances because a fresh second row supplies the final radii.

Use $η=δ/10000$, $T=4000η$. Precise edges receive $\lceil\log(800n)/(2η^2)\rceil$ independent trials. Coarse edges receive $\lceil513\log(2)/(2η^2)\rceil$. A coarse estimate has error above $η$ with probability at most $p=2^{-512}$. Across at most $3n$ precise edges the probability of any error above $η$ is below $0.01$. This uses fresh batches and the [exponential bound](SQUARE_SHOTS.md#upper-bounds).

## Schedule

1. Collect the precise row of label zero. Independently sample $M=\lceil4096 n^{1/3}\rceil$ uniform labels with replacement. For every draw collect its entire coarse row, using fresh trials even for repeated labels.
2. Choose the [Gram pivot and groups](SQUARE_ENDPOINT.md) from the precise row. Always collect the remaining precise pivot row. The separated case uses the chord estimator directly. For two tight groups, use the precise reference row to select a near-group endpoint and collect its precise row within that group. For the far group use the rule below. All second-batch choices precede all second-batch outcomes.

The previous payoff error bounds of $140η$ cover the separated case, between-group pairs and near-group pairs. The far group lies on an arc of length at most $π/6$. An inverted good score there has distance error at most $128η$ after clipping to the range for $[0,7π/16]$.

Let $k$ be the far size. Skip empty groups. Choose $b$ uniformly from **all** far labels, independently of the sampled columns given the reference row. Let $B=\min(k,\lceil n^{4/3}/k\rceil)$. If $B=k$, select all far labels. Otherwise, for each far $i$ and sampled far $j$ form
$$|\widehat d(i,j)-\widehat d(b,j)|.$$
Both entries are in column $j$. Use the $\lceil Mk/(64n)\rceil$-th largest comparison as preliminary radius, or zero if there are too few. Select the $B$ largest preliminary radii.

In batch two collect a precise row from $b$ within the group and a separate coarse table from the selected labels to every far member. The latter uses at most $Bk≤n^{4/3}+n$ pairs. Together with the sampled columns and precise rows the cost is $O((n^{4/3}+n\log n)/δ^2)$.

## Why the selection tolerates errors

Write $r_i$ for the precise second-row radius. For analysis one may generate this row before inspecting the sampled columns, because its distribution given the reference row and $b$ is independent of those columns. Condition on the reference, $b$ and this precise row with their stated error bounds. Do not condition on the success of any data-dependent endpoint estimates. Call a label significant when $r_i>3T$ and let $m$ be their count. A selected label is accepted when $r_i>T$.

Suppose $B<k$ and set $λ=k/n^{2/3}>1$. Except with probability at most $1/8$, $b$ has at least $k/16$ far members weakly on each side by rank. For such a $b$ and any individual $i$, each independent draw has probability at least $k/(32n)$ of finding an equality witness on the opposite side of $b$ with both entries good. The comparison then differs from the true radius by at most $256η$. A comparison above the true radius by more than $256η$ requires a bad entry and a far draw, with probability at most $2pk/n$.

Put $s=Mk/(64n)≥64λ$. The witness count has mean at least $2s$, so the probability of fewer than $\lceil s\rceil$ witnesses is at most $\exp(-s/4)$ by the binomial lower-tail bound. Indeed Markov applied to $2^{-X}$ gives $2^s\exp(-s)$. For bad comparisons Markov on $2^X$ gives at most $2^{-s}\exp(128ps)$. Thus each preliminary radius differs from $r_i$ by at most $384η<T$ except with probability at most $u=2\exp(-16λ)$.

No union over all rare errors is required. The expected numbers of failures overall and among significant labels are at most $ku$ and $mu$. With failure probability at most $2ku/B+2u≤2(λ^2+1)u$, at most half the slots can be occupied by bad estimates and at least half the significant labels are good (ignore the second requirement if $m=0$). If all good significant labels were selected, at least $m/2$ are accepted. If one was omitted its preliminary radius exceeds $2T$, so every selected good label must be accepted. In either case the accepted count $a$ is at least $\min(B,m)/2$. This holds immediately for $B=k$ as well.

## Recovering relative signs

Orient the accepted labels sequentially using votes from all earlier accepted labels, fixing the first sign arbitrarily. Then orient each remaining significant label from all accepted labels. Set the other coordinates to zero. All votes use the independent coarse second table. As in the [one-batch proof](SQUARE_ONE_BATCH.md#recover-signs-without-a-simultaneous-bound-on-every-edge), opposite sign predictions at true radii differ by more than $1/100$ of the smaller radius. Here this exceeds $38η$, while each prediction has error at most $16η$ from radius uncertainty. A good observation therefore votes correctly given correct preceding signs.

Conditional on the chosen sets and precise row, the probability of any anchor error is at most $\sum_{j≥1}(2\sqrt p)^j$. The remaining significant labels contribute at most $m(2\sqrt p)^a$ for $m>0$. If $m≤B$ use $a≥m/2$. Otherwise use $a≥n^{1/3}/2$ and $m≤n$. Both bounds are below $0.01$ uniformly. This completes the probability budget with room to spare. Up to reflection and translation each far position has error at most $3T+128η$, so pair scores have error at most $2(3T+128η)/16<δ$.

The [implementation](square_two_batch.py) separates design, selection and decoding. The [tests](test_square_two_batch.py) exercise the schedules using synthetic perturbed means and a reduced deterministic column set. They do not certify the sampling probabilities. The argument is written mathematics. Its large constants make the direct planner preferable in practice.
