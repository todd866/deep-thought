# Two batches across the full precision range

Use the [fresh independent trial model](SQUARE_SHOTS.md), including its simultaneous success probability $2/3$ and $0<δ≤π/384$. Set $H=nδ^6$ and $L=\log(2+H)$. The worst-case expected two-batch trial cost has order

$$\frac n{δ^2}\left(\log n + \min\left\{n^{1/3},\frac{L}{δ^2}\right\}\right).$$

The constants are absolute. For bounded $H$ the [sampled-reference upper bound](SQUARE_TWO_BATCH.md) and the [hybrid lower bound](SQUARE_SHOTS.md) already agree up to constants. For large $H$ the logarithm measures how much the first record must narrow the set of possible special pairs. This is a written proof.

## Lower bound by testing a list of candidates

Keep $t=32δ$ and use $J=nt^6=32^6H$ for the lower bound. As $H$ tends to infinity, $\log J$ and $L$ are comparable. We prove $Q=Ω(n\log J/t^4)$ by contradiction along any sequence with $J→∞$ and $Q=o(n\log J/t^4)$. Here $Q$ bounds expected total cost on **every** fixed configuration. Take $k=\lfloor nt^2/\log J\rfloor$. It diverges and is asymptotic to the unfloored quantity.

Use the same hidden subset $I$, special pair and signs as in the fresh-trial proof. Include the hidden indices and random tape in the laws for analysis, while the observer still sees only its own observations and tape. Write $P_+,P_-,P_0$ for the laws of these variables and the first record in the two worlds and the baseline. The second trial list is determined by that record and tape.

1. The true sign worlds differ only on the special pair. Its expected first-batch multiplicity is at most $Q/\binom n2$ since the first list is independent of the hidden indices. The product bound gives $\operatorname{TV}(P_+,P_-)≤\sqrt{5Qt^2/\binom n2}=o(1)$.
2. In the second list let $E$ mean that the special pair receives at least $1/(720t^2)$ trials. Compare the full sign laws by first changing the second-outcome kernel while keeping $P_+$ fixed, then changing the first law while keeping the minus kernel fixed. Outside $E$ the conditional variation is at most $\sqrt{5/720}=1/12$. On $E$ use one. The special-score test needs variation at least $1/3$, so $P_+(E)≥1/6$ eventually.
3. Under $P_0$ the special pair is uniform in $I$ given $I$, the first outcomes and tape. At most $720t^2$ times the second trial count can qualify for the list. Therefore $P_0(E)≤720t^2Q/\binom k2=o((\log J)^3/J)$. Grouping likelihoods by $E$ yields $D(P_+\Vert P_0)≥P_+(E)\log(1/P_0(E))-\log 2=Ω(\log J)$.
4. First-batch relative entropy adds conditionally on the tape and indices. The same edge counts as in the hybrid bound and the Bernoulli inequality $D(p\Vert q)≤81(p-q)^2$ give $D(P_+\Vert P_0)≤81Q(6kt^2/n^2+4t^4/n)=o(\log J)$. This contradicts step 3.

The simultaneous bit-string bound additionally gives $Ω(n\log n/δ^2)$. Taking the larger lower bound suffices for the sum up to a factor two.

## Upper bound by adjusting the first screen

For $H≤1$ use the earlier high-precision algorithm. Otherwise retain its precise reference, Gram pivot, near endpoint, sign votes and tolerances $η=δ/10000$, $T=4000η$. The far group contains $k$ labels on an arc around the perpendicular. Skip it if empty. Select the top
$$B=\min(k,\lceil n(δ^{-2}+\log n)/k\rceil)$$
preliminary radii. This permits at most $n(δ^{-2}+\log n)+n$ coarse sign queries, each costing $O(δ^{-2})$ trials. Unless all are selected, $B≥\log n$, enough for the previous majority bound even at fixed precision and arbitrarily large $n$.

Both preliminary data sources below are collected **before** learning $k$. Choose the source after batch one. The final radii come from independent second-batch data.

**Large group, $k>nδ^2$.** Sample $\lceil4096 L/δ^2\rceil$ coarse columns with replacement. Use the previous central-origin procedure and measure a final precise row from the chosen origin. Write $z=k/(nδ^2)>1$. Conditional on a central origin and accurate final row, the same witness calculation bounds each preliminary failure probability by $u=2\exp(-16Lz)$. Indeed the expected number of sampled far columns is at least $4096Lz$. Since $k/B≤1+Hz^2$, the selection failure bound $2(k/B+1)u$ is below $0.01$.

**Small group, $k≤nδ^2$.** Take the perpendicular to label zero as the origin. The radius $a$ in this arc is at most $π/12$. The reference score is $g(a)=f(π/2-a)$. For $0≤a≤b≤π/12$,
$$g(a)-g(b)≥\frac{\sqrt2}{32π}(b^2-a^2)≥\frac{\sqrt2}{32π}(b-a)^2,$$
by integrating $-g'(s)=(\sqrt2/16)\sin(s/2)$. The same bound holds through $π/2$. Thus score error at most $η^2$ implies radius error below $9η$ after clipping and inversion. In the first batch take an independent screening row from label zero to all labels with $\lceil16L/η^4\rceil$ trials per edge. Smaller scores rank first. In batch two repeat this row only to far labels with $\lceil\log(800n)/(2η^4)\rceil$ trials per edge. This supplies simultaneous accurate radii except with probability below $0.01$. The independent preliminary per-label failure probability is at most $u=2\exp(-32L)$. Rank by raw score, resolving clipped ties in raw-score order. Good preliminary and final estimates differ by less than $T$. Here $k/B≤1+H$, so again $2(k/B+1)u<0.01$.

In both cases apply the [accepted-anchor count and independent sign voting argument](SQUARE_TWO_BATCH.md#why-the-selection-tolerates-errors). With $B≥\log n$ in the capped case, the large-vote tail is at most $n(2\sqrt{2^{-512}})^{(\log n)/2}$. The small-group second row costs $O(k\log n/δ^4)≤O(n\log n/δ^2)$. The screening row and coarse columns together cost $O(nL/δ^4)$. All other costs fit their sum. For $H≥1$, $L/H^{1/3}$ is bounded, so this is within a constant of the displayed rate even where the other branch of the minimum is smaller.

[Allocation and decoding](square_two_batch.py) expose the trial counts separately for each table. Use independent samples for screening, refinement, regular rows and sign votes, even on repeated pairs. [Tests](test_square_two_batch.py) evaluate counts at large $n$ and exercise the perpendicular branch at reduced scale. They do not simulate the asymptotic population or verify the information-theoretic argument.

[Lean](SquareShotList.lean) checks the ranking displacement, list hit probability and information inequalities under their scalar hypotheses.
