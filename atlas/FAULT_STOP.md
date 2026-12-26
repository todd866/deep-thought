# An answer can stabilise without a reliable stopping signal

Keep the [shared fault model](SHARED_FAULT.md) with 49% individual
errors and fresh regimes. Ask whether **some finite panel size** can
perform the balanced history task. The observer sees actual error signs,
may return to any previously opened regime, and can use unlimited memory,
randomness and computation. A final answer must follow finitely many
readings. There is no deadline and no promised upper size.

For any d ≥ 1 the observer can even be given the exact laws of all
panels through width d. There is a failing population A for which every
rule with wrong final answer probability at most α < 1/2 on each
population satisfies

    Pr_A(never give a final answer) ≥ 1 − 2α.

At 1% risk this is at least 98%. The bound is tight if abstention is
allowed. Guess each answer with probability α and otherwise abstain.
The impossibility holds even under a promise of limiting contrast
either 1/10 or 1. It is not caused by uncertainty arbitrarily close
to the contrast threshold of 1/3.

Yet a provisional answer can stabilise correctly almost surely for
every population. There is also a one-sided test that stops almost
surely on success with a controlled false alarm probability on failure.

## An explicit path with fixed low-order observations

Put 9/10 of A at zero bias and distribute 1/10 equally over d+1 nodes
xᵢ = 1/10 + i/(5d), i = 0,…,d. This gives mean 1/50. For positive
integer r move the zero atom to

    ε = 1/(1000 d(d+1) 12^d r).

At node i add (9/10)(Lᵢ(0)−Lᵢ(ε)) to the weight, where Lᵢ is the
degree-d Lagrange basis polynomial for these positive nodes. Interpolation
preserves every expectation of degree at most d, including total mass.
The laws differ at d+1 since the polynomial z ∏ᵢ(z−xᵢ) vanishes on
A and has a nonzero contribution at ε.

To check positivity, |Lᵢ(0)| ≤ (1.5d)^d/(i!(d−i)!) ≤ 12^d using
binom(d,i) ≤ 2^d and d! ≥ (d/e)^d. The ratio Lᵢ(ε)/Lᵢ(0) is a product
of d factors 1−ε/xⱼ between zero and one, hence differs from one by
at most 10dε. Each correction has magnitude ≤ 9/(1000(d+1)r),
strictly less than the original weight. The perturbed laws Bᵣ have
only positive biases and converge component by component to A.

By the [majority criterion](FAULT_EDGE.md), limiting contrast equals
the mass on strictly positive biases. Thus Bᵣ eventually succeeds and
A always fails. The alternatives require ever larger panels, since
each fixed-width contrast converges to A's value, at most 1/10.

## What a final answer commits the observer to

Fix a reading budget t. Pre-sample t independent panels of t signs
each. Assign a row to each new regime and use its next unused sign on
each return. This simulates any adaptive policy up to t readings.
Conditional on this finite array, the probability of declaring failure
by t is a fixed number determined by the rule and its random seed law.
All supplied low-order information is identical. Array probabilities
are finite products of panel pattern probabilities, continuous in
weights and biases. Hence for every fixed t,

    Pr_A(final failure by t) = limᵣ Pr_Bᵣ(final failure by t) ≤ α.

Now let t grow. Continuity from below gives the same bound for ever
declaring failure on A. Declaring success on A is an error, also
bounded by α. This proves the abstention bound without exchanging
the two limits. It rules out even an almost surely terminating rule
with infinite expected running time. A fixed known pair of different
laws can still be distinguished by repeated sampling at a suitable width.

## What remains learnable

At stage j ≥ 1 read ceil(2j⁴/α) independent width-j panels for 0 < α < 1/2.
Average their majority signs, counting ties as zero. Propose success
if the average strictly exceeds 1/3 + 1/j. Otherwise propose failure.
Each estimate misses its mean by more than 1/j with probability at most
α/(2j²) by the variance bound. Their sum is less than α.

On failure each mean is below 1/3, so the probability of ever proposing
success is at most α. Almost surely only finitely many estimates miss
their tolerance, by the summable bound. On success the limiting mean
strictly exceeds 1/3. Indeed equality would require zero majority error
at every positive bias at a successful finite width, forcing 1/3 mass
at bias one, inconsistent with mean 1/50. Thus the proposals stabilise
correctly on both classes. Stopping at the first success gives the
one-sided rule. A long string of failure proposals gives no comparable
permission to stop.

## Verification boundary

[Lean](FaultStop.lean) checks continuity reductions, the two successive
limits for refusal, the abstention arithmetic and positive convergence
for a score with a strict limiting gap. [Audit](check-fault-stop.sh).
The interpolation construction, adaptive simulation and probability
bounds are paper arguments. [Exact code](fault_stop.py) gives the laws
and stage rule. [Tests](test_fault_stop.py) check selected orders through
20, shrinking finite-panel differences and the decision thresholds.
The result concerns statistical observation with unknown laws. It is
not an undecidability claim about a fully specified mathematical model.

[The clock as memory](FAULT_CLOCK.md) separates autonomous finite-state learning from learning with sparse external timing cues.
