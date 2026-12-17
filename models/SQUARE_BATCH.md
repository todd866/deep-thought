# The price of waiting for measurements

Consider $n≥3$ fixed, labeled planar lines at arbitrary angles. An observation returns the [expected pair payoff](SQUARE_HARMONICS.md) within absolute error $ε$, with arbitrary bounded errors. A deterministic observer submits a batch of pairs simultaneously and can use the answers to choose the next batch. Its goal is to estimate **all** pair payoffs to absolute error at most $Cε$ for a fixed constant independent of $n$ and $ε$.

For $C=140$ and all sufficiently small positive $ε$, the worst-case number of pair queries has the following orders. The lower bounds hold for every fixed finite positive $C$ once $ε$ is small enough depending on $C$.

| Batches available | Required pair queries |
|---|---|
| One | $n(n-1)/2$ |
| Two | $Θ(n^{4/3})$ |
| Three or more | $Θ(n)$ |

These are bounds for fixed configurations and bounded-error expectations. The number of game trials, output enumeration time, randomized success probabilities and moving configurations are separate questions. In particular the two-batch lower bound uses positive noise.

## The hidden pair

Write $A=π/2$, $t=\sqrt ε$. Place two special lines at $A+t,A+t$ in one world and $A+t,A-t$ in the other. Every other line is at zero or $A$. Only the special pair changes payoff. Against zero, reflection about $A$ preserves the score. Against $A$, evenness preserves it. The special pair differs by $f(2t)-f(0)\sim t/8>2Cε$ for sufficiently small $ε$. This immediately forces every pair in a single fixed batch.

Suppose the first batch contains $M$ distinct pairs. There is an independent vertex set $I$ of size at least $n^2/(2M+n)$. In a random ordering, keep each vertex preceding all its neighbors. These vertices are independent and their expected number is $\sum_i1/(1+\deg i)≥n^2/(2M+n)$ by Cauchy–Schwarz.

Answer the first batch as though all of $I$ were at $A$ and all other vertices at zero. If any pair in $I$ is absent from the second batch, choose it as the special pair above. Both fixed worlds fit the first answers. No edge inside $I$ was measured, and on every affected cross edge the discrepancy is
$$ f(A)-f(A±t)=\frac{\sqrt2}{8}(1-\cos(t/2))≤\frac{\sqrt2}{64}ε.$$
Return exact common answers in batch two. Those answers can reveal which vertices moved by magnitude $t$, but cannot reveal the relative sign. The second batch was fixed before seeing those answers. The observer therefore fails in at least one world. Determinism lets us construct both configurations in advance by simulating the first transcript.

Thus batch two must contain every pair in $I$. Either $M≥n^{4/3}$ or $|I|≥n^{2/3}/3$, yielding the claimed lower bound. For any number of batches, the all-coincident transcript requires a connected graph by the [component argument](SQUARE_ENDPOINT.md).

## The matching two-batch construction

Use the [endpoint policy](SQUARE_ENDPOINT.md) for its error constants, separated case and cross-group estimates. Batch one queries the first reference row and the internal cliques of disjoint blocks of width $w$ nearest to $n^{1/3}$, with a possible shorter last block. The first row alone identifies the pivot and, in the clustered case, the two groups. Batch two always queries the pivot row. In the separated case this suffices.

In the clustered case each group lies in a lifted interval of length $π/6$. Within each nonempty group-block intersection choose two members maximizing the estimated distance from the clique data. Repeat a singleton twice. Batch two also measures all pairs among the chosen landmarks within each group.

The inverted distances have error at most $e=32ε/\sqrt2$. Order the two true landmark coordinates $l≤r$ for the proof only. Every member $x$ satisfies $l≤x+2e$ and $x≤r+2e$ because neither distance to a landmark exceeds $r-l+2e$. For any target $z$ in the group estimate $|x-z|$ by
$$\max_{a∈\{l,r\}}(\widehat d(a,z)-\widehat d(a,x)).$$
If the target distances have error at most $b$ and the local distances error at most $e$, the result has error at most $5e+b$. The triangle inequality bounds excess by $e+b$. For $x≤z$ the left landmark gives a deficit at most $4e$ before observation errors, and for $z≤x$ use the right landmark.

Apply this rule first to estimate distances from one member to the other block's landmarks using measured landmark pairs. This costs $6e$. Apply it again to recover the desired distance within $11e$. Clipping to the interval and applying the payoff costs at most $11e/16<140ε$. No landmark ordering is needed by the estimator.

For $k=⌈n/w⌉$ blocks the query count is at most $2n+n(w-1)/2+4k^2$. Each group uses at most $2k$ landmarks. In three batches the first reference row suffices initially, the pivot row and one local origin row per group fit in batch two, and the two local farthest-point rows fit in batch three. This is the earlier linear endpoint policy.

[Lean](SquareBatch.lean) verifies the noisy landmark bound, approximate diameter bracketing and incident-edge symmetry given the two reflection laws. The complexity proof is written mathematics. The [implementation](square_batch.py) uses a batch callback with no later queries during prediction. [Tests](test_square_batch.py) check the schedules and enumerate the possible hidden pairs of a five-vertex independent set.

## Randomized observers with fixed noisy tables

The same three orders hold for worst-case **expected** query count with probability at least $2/3$ of simultaneous accuracy on every fixed instance. An instance fixes the angles and one bounded-error response per pair before the observer draws any coins. Repeated queries return the same value. Thus even noise that never adapts to queries suffices for these lower bounds. This model permits systematic error and does not describe averaging fresh independent samples.

For two batches write $Q_1$ for the expected first batch size and $Q_2$ for the largest expected second batch size over fixed instances. For every integer $2≤k≤n$,
$$\frac13≤\frac{2k-3}{\binom n2}Q_1+\frac{Q_2}{\binom k2}.$$

Pick a uniform $k$-subset $I$ independently of the observer and a uniform special pair inside it. Use the two hidden-pair worlds above. In both tables put the unperturbed maximum on every edge crossing from $I$ to its complement, and exact scores elsewhere. This error is legal by the cosine estimate. Use the same random tape for both worlds and for the unperturbed baseline with the same $I$, including all random choices made after receiving answers.

* The first batch can depart from the baseline only on edges inside $I$ incident to a special vertex. There are exactly $2k-3$ such edges. By symmetry each fixed first query lands there with probability $(2k-3)/\binom n2$. A union bound averaged over the tape gives the first term.
* Conditional on $I$ and the tape, the baseline second batch is independent of the special pair. The chance it contains that pair is at most its size divided by $\binom k2$. Average using the baseline's expected cost. This event is evaluated **without conditioning on first-batch failure**, which could bias the pair.
* Outside the union the first views equal the baseline, hence the second queries agree. Their answers coincide between the two perturbed worlds even when some differ from baseline. At most one prediction can succeed on both sides of the missing edge gap, meaning the two success indicators sum to at most one. On the union their sum is at most two. The expected sum is at least $4/3$, giving the inequality.

Taking $k=\lceil n^{2/3}\rceil$ forces worst-case expected total cost $Ω(n^{4/3})$, since each batch expectation is bounded by that cost. In one batch a uniform special pair is hit with probability at most the expected query count divided by $\binom n2$, giving the quadratic order. For any number of batches, compare the coincident baseline to a single uniformly selected line rotated by $π/2$. Their transcripts agree until an edge incident to that line is queried. Baseline expected cost $Q$ bounds that probability by $2Q/n$, giving the linear order.

**Allocating work between batches.** For $1≤w≤\sqrt n$ the implementation accepts `block_width=w` and uses $O(nw)$ first queries and $O(n^2/w^2)$ second queries. Conversely, given $Q_1≤K n w$ for fixed $K≥1$, choose $k=\lfloor n/(64Kw)\rfloor$ for sufficiently large $n$. The first term is at most $1/8$, forcing $Q_2=Ω_K(n^2/w^2)$. This quantifies the cost of limiting the first batch.

[Lean](SquareRandomBatch.lean) checks the incompatibility of separated predictions, the paired success inequality and its weighted finite average. The sampling and coupling arguments are written proofs. The [finite checks](test_square_random_batch.py) enumerate first-query incidence through nine vertices, replay a shared tape and exercise six block widths.

With [fresh independent win/loss trials](SQUARE_SHOTS.md), repeated measurements provide new information. The comparison then depends on target precision as well as population size.
