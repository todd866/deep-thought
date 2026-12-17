# Feedback with fresh win/loss trials

Fix $n≥3$ labeled lines and the [common-plane expected payoff](SQUARE_HARMONICS.md). Each requested trial is a fresh independent Bernoulli draw at that pair's payoff. One batch fixes every pair and repetition count before receiving any outcomes from that batch. The observer may randomize. It must estimate **all** expected payoffs simultaneously within $δ$ with probability at least $2/3$ for every fixed configuration.

Let $Q$ be worst-case expected total trials. For $0<δ≤π/384$ the following bounds hold up to absolute constants. Write $L=\log n$ and $M=\min(n^{4/3}/δ^2,n/δ^4)$.

| Batches | Lower bound | Upper bound |
|---|---|---|
| One | $n^2/δ^2$ | $n^2/δ^2$ |
| Two | $Q_2$ | $Q_2$ |
| Three or more | $nL/δ^2$ | $nL/δ^2$ |

Here $Q_2=(n/δ^2)(L+\min\{n^{1/3},δ^{-2}\log(2+nδ^6)\})$. The [list argument and screening algorithm](SQUARE_SHOT_LIST.md) give the matching two-batch order. The simpler bounds involving $M$ below are intermediate steps.

These are properties of this statistical experiment. Sampling a moving system, correlated readout and nonstationary noise require other models. No priority claim is made. The [two-batch construction](SQUARE_TWO_BATCH.md) closes the gap for $δ≤n^{-1/6}$. The [one-batch proof](SQUARE_ONE_BATCH.md) removes the direct averaging logarithm using three independent tables collected simultaneously.

## Upper bounds

For at most $B$ selected pairs and failure probability $ρ$, use
$$m=\left\lceil\log(2B/ρ)/(2e^2)\right\rceil$$
trials per selected pair for tolerance $e$. Conditional on the choices, the fresh mean misses by more than $e$ with probability at most $2\exp(-2me^2)$. Indeed the log moment generating function of a centered Bernoulli variable vanishes with its first derivative at zero and has second derivative at most $1/4$ (a tilted Bernoulli variance). Integrate twice and apply exponential Markov bounds with parameter $±4e$. Sum the conditional failure probabilities over query positions, including only positions reached. This works with adaptive pair selection.

Use the [batch algorithms](SQUARE_BATCH.md) with $e=δ$ for all pairs or $e=δ/140$ for block and endpoint schedules. The extra two-batch option uses the [Gram estimator](SQUARE_GRAM_READOUT.md) with $e=δ^2/3$. Its worst missing score error is at most $\sqrt{6·64\sqrt2 e}/16≤δ$. The first row determines the second reference, so two batches suffice. This gives the second term of $M$ after sampling. Ignoring constants, the two direct planner bounds cross at $δ=n^{-1/6}$.

## Testing with a hidden sign

Use $t=32δ≤π/12$. Take a uniform subset $I$ of size $k≥2$ and a uniform special pair inside it, independent of all observer coins. Baseline lines in $I$ are at $A=π/2$ and the rest at zero. In world $+$ both special lines move to $A+t$. In world $-$ the second moves to $A-t$ instead. Only their mutual payoff differs between the two worlds. The gap is at least $2t\sqrt2/32>2δ$ by the derivative on $[0,π/6]$. Thus for each fixed choice of hidden indices, thresholding the reported special score at the midpoint distinguishes the worlds with success at least $2/3$ each. Their transcript total variation is at least $1/3$. The test may know the hidden indices even though the observer does not.

Write $H^2(P,Q)=\sum(\sqrt P-\sqrt Q)^2$. Total variation squared is bounded by $H^2$ by Cauchy–Schwarz applied to the difference of squares. For product laws $H^2$ is at most the sum of the component values because $1-H^2/2$ multiplies. For Bernoulli parameters in the payoff range, success and failure probabilities exceed $1/9$. Taking square roots therefore gives $H^2≤5(p-q)^2$ by rationalization. These inequalities apply conditionally on any fixed tape and prescribed trial list. Averaging conditional variation and using Cauchy–Schwarz bounds its square by the average of the bounds on squared variation.

**One batch.** The special pair receives $Q/\binom n2$ trials on average at most. Its gap is at most $t$ by the slope bound. The average squared variation bound is $5t^2 Q/\binom n2$, proving the first lower bound.

**Two batches.** For each sign compare its true run to a hybrid using baseline outcomes for the entire first batch followed by fresh outcomes from that sign's true configuration. Both runs apply the same second-stage rule to whatever first record they receive. Thus conditional on the same first record and tape the continuation kernels agree. Integrating a function valued in $[0,1]$ against the first-record laws cannot increase total variation. No assumption that the actual second lists coincide is needed.

For a fixed first trial the probability of an edge inside $I$ incident to a special vertex is $(2k-3)/\binom n2≤6k/n^2$. Its payoff shifts by at most $t$. A cross edge incident to a special vertex occurs with probability at most $4/n$ and shifts by at most $t^2$ because the payoff derivative vanishes at $A$. Other trials have no shift. Each sign's mean variation from its hybrid is therefore at most $\sqrt{Qa}$ with
$$a=30kt^2/n^2+20t^4/n.$$

The two hybrids have identical first-record laws. Given $I$, the tape and this baseline record, the second list is fixed independently of the special pair. Only trials on that pair separate the hybrid continuations. Its expected multiplicity is at most $Q/\binom k2$ since the second list is selected exactly as on a genuine baseline instance. Conditional product bounds followed by averaging give mean variation at most $\sqrt{Qb}$ for $b=20t^2/k^2$. This counts repeated trials, including when the pair is selected rarely but sampled many times.

The triangle inequality gives $1/3≤2\sqrt{Qa}+\sqrt{Qb}$ and hence $1/27≤Q(2a+b)$. Set $k=\lceil n^{2/3}\rceil$ to obtain $Q=Ω(M)$. Unlike the [fixed table](SQUARE_BATCH.md), each cross edge can now leak information at order $t^4$ per trial.

## Why full simultaneous accuracy costs a logarithm even with feedback

Fix one reference line at zero and place each of the other $d=n-1$ lines independently at zero or $2t$. Reading the reference scores to accuracy $δ$ decodes the entire bit string because the two possible scores are separated by more than $2δ$. For configuration $x$ let $P_x$ be the transcript law including the random tape. For neighbor $y$ differing in bit $i$, let $p_{xy}$ denote the probability under $x$ of decoding exactly $y$. Thus $\sum_{y\sim x}p_{xy}≤1/3$.

Group transcripts by the event of decoding $y$. Convexity of $s\log s$ on the event and complement gives
$$D(P_y\Vert P_x)≥(2/3)\log(1/p_{xy})-\log 2,$$
since that event has probability at least $2/3$ under $y$ and binary entropy is at most $\log 2$. Average over directed edges and use convexity of $-\log$ to get at least $(2/3)\log(3d)-\log 2$.

Conversely the log likelihood ratio is a sum over observed trials. Given the tape and past, the next query rule is identical. Only edges incident to $i$ contribute. Each contributes conditional expected log ratio at most $81t^2$ by $\log u≤u-1$, the bound $|p-q|≤t$ and $q,1-q≥1/9$. Expected finite cost permits summation since individual log ratios are bounded. For fixed $y$, summing over neighboring flips charges each trial at most twice. The directed average is at most $162t^2 Q/d$. Comparing proves the universal lower bound.

The probability and geometry proofs above are written arguments. The [planner](square_shots.py) chooses among conservative caps. [Tests](test_square_shots.py) use seeded binomial counts without generating individual trials and enumerate single-trial distance bounds. Simulations are implementation checks, not confidence certificates.

[Lean](SquareShots.lean) verifies the finite product deficit, scalar square-root inequality and the algebraic testing bound conditional on the three variation estimates.

Allowing [higher-dimensional center lines](SQUARE_MATCHING.md) with the same pair response changes the optimal adaptive cost. A matching construction hides isolated score changes even near a common direction.
