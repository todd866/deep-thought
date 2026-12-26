# How a tolerance changes the price of deterministic memory

For the [same stationary source](ARROW_PERIOD.md), let D(k,N) be the minimum
total variation distance between its N-bit law and a uniform-phase binary
loop of length at most P = 23 × 2^(k−1), k ≥ 1. Total variation is the
largest discrepancy in the probability of any event in one recording.

* Zero error lasts through exactly 11k+2 bits.
* At N = floor(11.5k + x√k/2), D(k,N) tends to Φ(x), the standard normal CDF.
* Thus for any fixed tolerated error strictly between zero and one, the
  minimum log₂ period per recorded bit tends to 2/23 instead of 1/11.

For k = 10,000 the exact horizon is 110,002 bits. An explicit loop still
achieves less than 1% error at 114,870 bits. By 115,300 bits **every**
loop within budget has more than 99% error. These are rational binomial
bounds. No exponentially long loop was generated for this example.

## Two finite bounds

Write Sᵣ = 11r + Binomial(r, 1/2) for the length of r independent choices
between A = 0M and B = 01M, M = 1011100010. For every integer g ≥ 0,

    Pr(Sₖ₊ᵍ ≤ N−21) − 23/2^(g+1) ≤ D(k,N) ≤ Pr(Sₖ₋₁ ≤ N−4).

**Achievability.** Use the order-k de Bruijn loop from the exact construction.
At a stationary start the current word and its offset have the target law.
Conditional on both, the next k−1 choices are independent fair bits in both
models. Couple those choices identically. The remaining current word gives
at least one matching bit and the next unknown word starts with the same
two bits in both systems. Therefore agreement lasts at least 3+Sₖ₋₁ bits.
An event probability can differ only on the exceptional samples.

**Converse.** Start at the first fully visible M and move to its end.
If the starting word has at least ten remaining bits this costs at most
twelve bits. Otherwise the next word completes a marker within 9+12 bits.
The marker returns proved in [Arrow Slip](ARROW_SLIP.md) exclude false
boundaries. The subsequent r = k+g choices are fresh and fair. If their
total length is at most N−21, all r can be decoded by marker spacings.

For any candidate loop, list all r-choice strings successfully decoded
from its clips by this same rule, ignoring failures. There are at most P,
even if the loop has no relation to the encoding. The event of decoding a
short string outside this list has probability zero under the loop. Under
the target it has probability at least Pr(Sᵣ ≤ N−21) − P/2ʳ. This argument
also covers deterministic machines with arbitrary initial weights on at
most P states. The upper construction is a single reversible cycle.

## Sharp transition

Take g = ceil(log₂ k). The subtraction vanishes and g/√k tends to zero.
Both standardized binomial thresholds tend to x because each word has
mean 11.5 and standard deviation 0.5. The central limit theorem squeezes
D to Φ(x). Equivalently, with ε fixed in (0,1), the minimum log₂ period is

    2N/23 − Φ⁻¹(ε) √(2N/23)/23 + o(√N).

Indeed perturb the displayed coefficient of √N in either direction by
any fixed positive amount and round to integer k. The limiting errors
strictly bracket ε, and adjacent budgets differ by one bit. This also
gives the same expansion for minimum log₂ deterministic state count.
The error is for a single sampled clip. Repeated independent samples
can reveal a small discrepancy. The cost counts distinguishable states,
excluding the description or circuitry of the update rule.

[Lean](ArrowBudget.lean) checks the report count, missed-set inequality,
normalisation, coupling count, slack and marker timing arithmetic.
[Audit](check-arrow-budget.sh). [Tests](test_arrow_budget.py) compare 32
small histograms and certify the large example by exact integer arithmetic.
The stationary coupling, decoding argument and asymptotic deductions are
on paper.

[Unknown programs](ARROW_BLIND.md) require a single test against all loops and change the observation cost from logarithmic to linear in the phase budget.
