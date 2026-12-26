# How many ticks to see collective memory?

In the [shared fault model](SHARED_FAULT.md), an observer knows two
candidate populations with identical fault laws through order d ≥ 1.
Both have 49% individual errors. A fails the balanced history task at
every finite panel size. B succeeds at some finite size. At each tick
the observer sees the actual error signs of up to h cells sharing a fresh
hidden regime. The unknown population stays fixed. The observer may
adapt, keep the entire history and compute freely. Require a decision by
a fixed deadline with error at most 1/3 under each population.

* At h ≤ d even infinite observation gives identical transcript laws.
* At h = d+1 **every pair requires at least (2/27)·16^d ticks**.
  For some pairs 3,000,000·16^d ticks suffice using only a running
  count of odd parities. Thus the fastest possible distinction at this
  width takes Θ(16^d) ticks. Some pairs agree at still higher orders.
* For those same examples, h = 4·201²d⁴ permits a decision in 192 ticks.

At d = 10 even eleven simultaneous readings per tick require over
81 billion ticks. This counts independent regime draws. Taking readings
over time within one persistent regime changes the experiment.

## Why saving the whole record cannot beat the exponent

Exchangeability and fresh regimes let the observer simulate any allowed
strategy from independent complete h-vectors, revealing entries on demand.
At h ≤ d those vectors have identical laws at each tick. At m = d+1
write P and Q for the full one-tick laws and g for the difference in
mth moments of the bias Z. Expanding the conditional pattern probability
for a sign vector s cancels every lower degree, leaving

    P(s) − Q(s) = 2^(−m) g ∏ᵢ sᵢ.

The polynomial T_m(2z−1) has leading coefficient 2^(2m−1) by the
Chebyshev recurrence, and magnitude at most one on [0,1]. Subtract
its two expectations to obtain |g| ≤ 4^(−d). Hence one-tick total
variation is |g|/2. Parity achieves that distance. Other details of the
pattern can still affect likelihood ratios over multiple ticks.

By [the failure criterion](FAULT_EDGE.md), A has at least 2/3 mass
at zero bias, so P(s) ≥ (2/3)·2^(−m). Consequently

    H² = Σ(√P−√Q)² ≤ Σ(P−Q)²/P ≤ (3/2) g².

The affinity a = Σ√(PQ) multiplies over independent draws. For t ticks
the squared root-distance is 2(1−a^t) ≤ t H². It dominates squared total
variation by Cauchy–Schwarz applied to (√P−√Q)(√P+√Q) on the transcript.
The decision event needs a probability difference of at least 1/3.
Thus 1/9 ≤ (3/2)t·16^(−d), giving the bound.

## A pair reaching this time scale

Start with [the fourth-power pair](FAULT_ORDER.md). Mix each law with
the following weights, independently on each tick.

| Weight | Bias law |
|---|---|
| 19/20 | Its original law |
| 6/125 | Zero |
| 1/500 | One of two alternating sets of phases |

For the last component take the regular 2m-gon, with angles πj/m.
One population samples uniformly over even j and the other over odd j.
Use bias (1+cos θ)/2. Averaging exp(iℓθ) kills every frequency with
0 < |ℓ| < m on either set by the geometric sum. Thus all moments below
m agree, including mean 1/2. The new common mean is 19/(20·50)+1/1000
= 1/50. The mth Chebyshev expectations are +1 and −1, attaining the
moment bound. Choose which set goes to A so this difference reinforces
the original one. Then |g| ≥ 4^(−d)/500.

The observed parity sign has conditional mean Z^m and variance at most
one. Compare its sample average with the midpoint of the known means.
Chebyshev's inequality bounds either error by 4/(t g²), giving the
stated sufficient time. The counter needs only O(d) bits at that deadline.

A retains at least (19/20)(15/17)+6/125 > 4/5 mass at zero, so its
majority contrast is at most 1/5. At width 4·201²d⁴, original B has
bias at least 1/(201d²), hence majority error at most 1/4 by the
sample-mean variance bound. All other biases are nonnegative. Mixed B
therefore has contrast at least 19/40, above the 1/3 task threshold.
The majority sign means differ by more than 1/4. The same midpoint test
gives either error ≤ 64/t, so 192 ticks suffice. This observer measures
faults directly. A controller that only sees task outputs may learn less.

## Verification scope

[Lean](FaultTime.lean) checks the per-pattern root-distance estimate,
affinity iteration, time rearrangement and mixture margins. [Audit](check-fault-time.sh).
The statistical reduction and phase construction are paper proofs.
[Exact code](fault_time.py) evaluates the phase moments by expanding
cos^(2k)(θ/2) into Fourier coefficients. [Tests](test_fault_time.py)
check small polygons and every pattern weight through d = 15 including
the aggregate distance and observation budgets. No physical time unit
or universal limit on biological observation is assumed.

[The full width tradeoff](FAULT_WIDTH.md) shows that a quadratic panel can recognise a population whose memory task needs quartic width.
