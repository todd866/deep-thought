# An implicit decision bit closes the streaming cost gap

Use the [one-pass model and definitions](STREAM_COST.md), with n angles,
m = n−1, a = π²/6, A = 2/π, α = δ/A fixed in (0,1), and
R = (ln(am) + ln ln(am) + 1)/2. All state spaces are finite, of arbitrary
size. The initial state is fixed. The updates are deterministic and the state contains all persistent
memory. The prior mixture makes input angles independent uniform.

**Result.** The infimum of peak state entropy and the infimum of the
reset-inclusive local charge both equal, in bits,

    α R / ln 2 + h₂(α) + o(1).

The [gated accumulator](STREAM_COST.md) supplies the upper bound. Here
we derive the extra binary entropy term. Any sequence of controllers
achieving contrast at least δ with register path entropy per step at most
α R + O(1) nats must carry a persistent binary distinction. The labels
may change with the step. No literal flag register is required.

## A class defined by the whole path

Write pᵢ for the probability of the transition taken at step i conditional
on its old state. These probabilities are positive almost surely. Define

    h = −(1/m) Σ ln pᵢ,     Q = exp(−a Σ pᵢ²),     C = 1{Q ≥ 1/m}.

The [supporting line](STREAM_COST.md#lower-bound-from-a-single-path)
gives E Q ≥ α and h ≥ R(Q−exp(−am)), since Q ≤ exp(−am exp(−2h))
by AM–GM.
Markov factorisation gives m E h = H(S₁,…,Sₘ) in nats. On C = 1,
AM–GM gives h ≥ (1/2) ln(am/ln m). Therefore

    α−1/m ≤ Pr(C = 1) ≤ (α R + O(1)) / [(1/2) ln(am/ln m)] → α.

Also E[h 1{C=0}] = O(1), by applying the supporting line on C = 1
and subtracting its contribution from the upper budget. The two classes
have different information rates. The total possible absolute contrast
contributed by C = 0 is at most A/m by the same rectangle argument.

## Recovering C from individual states over a long interval

Let Tᵢ indicate pᵢ ≤ m^(−1/4). On C = 1 at most √m ln(m)/a steps can
violate this inequality, by the bound on Σ pᵢ². On C = 0 each Tᵢ = 1
costs at least (ln m)/4 in path information. Hence

    ε = (1/m) Σ Pr(Tᵢ ≠ C) = O(1/ln m).

Take j in the first and k in the last ceil(m/√ln m) positions with the
smallest respective errors. Both errors tend to zero and k−j = m−o(m).
At each i from j through k−1 define dᵢ(s) as a majority prediction of
Tₖ conditional on Sᵢ = s, with a fixed tie rule. These decoders may
depend on the controller and position, but need no other observed state.

If dᵢ(Sᵢ) first disagrees with Tⱼ at i, this event is known from the
history up to i. Conditional on that history, Tₖ has exactly its law given
Sᵢ by the Markov property and k > i. The probability of Tₖ disagreeing
with Tⱼ is therefore at least 1/2 on that event. The first failures are
disjoint, so

    Pr(any dᵢ(Sᵢ) ≠ C on this interval)
      ≤ Pr(Tⱼ ≠ C) + 2 Pr(Tⱼ ≠ Tₖ) = o(1).

Thus a single common class is recoverable simultaneously across almost
all positions with high probability. C was defined from the entire path.
It need not be predictable at the first step or equal the final answer.

## The missing entropy

For every adjacent pair inside this interval, the decoded pair converges
in distribution to (C,C) with limiting class probability α. The error
bound is uniform over positions. By continuity on the four-point alphabet
and data processing, I(Sᵢ₋₁; Sᵢ) ≥ h₂(α) − o(1) bits uniformly there.
Outside the interval these quantities are nonnegative. Markov factorisation
now gives in bits, with S₀ blank,

    (1/m) Σ H(Sᵢ) = H(S₁,…,Sₘ)/m + (1/m) Σ I(Sᵢ₋₁; Sᵢ)
                  ≥ α R / ln 2 + h₂(α) − o(1).

Peak entropy dominates the mean and the local charge dominates the peak.
For a uniform lower bound, split at E h = α R + ln 2 in nats. Above
that cutoff the path entropy alone suffices since h₂(α) ≤ 1 bit.
Below it all error bounds above use the same fixed additive budget. This closes the asymptotic gap
for fixed contrast. The finite 64-angle bracket is unchanged.

The class describes which paths can preserve a collective harmonic. It
does not imply that the controller consciously selects a mode or that this
charge equals dissipated heat. No claim is made for external hidden memory,
dependent inputs or joint access to several angles.

[Lean](PhaseParity.lean) checks the budget algebra, disjoint first-error
aggregation and entropy transfer given their premises. The Markov,
Fourier and asymptotic arguments are analytic. [Tests](test_persistent_flag.py)
check the finite first-error inequality and entropy identity on 625 short
chains, plus a rotating-label example and the asymptotic witness. The
short chains test the inequalities, not the asymptotic hypothesis.

[Circle decoder](PHASE_DECODER.md) recovers the running phase and the rotation law on active paths.
