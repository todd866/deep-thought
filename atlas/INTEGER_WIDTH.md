# The width jump occurs at equality

In the [late-question experiment](LATE_QUERY.md) let d be fixed, m the
number of rounds, each target fraction strictly between zero and one,
and S their fixed sum. The minimum number of reachable register states
required at peak satisfies

    W_min = Θ(m^((floor(S)+1)/2)).

The lower bound allows arbitrary deterministic updates from a whole fresh
round at once, with no other persistent memory. The upper bound works
with scalar updates. Targets are exact lower limits on achieved contrasts,
not limits approached from below. The constants are not uniform as
targets vary. There is no leading path entropy constraint in this result.

The [variance proof](PEAK_WIDTH.md) covers noninteger S. For an integer
S = k, 1 ≤ k < d, packing consecutive active intervals using k+1 slots
provides the upper bound, since S/(k+1) < 1. We prove the missing lower
bound below. For example at two targets of 1/2 each the required peak
is linear in m, even though the fraction of jointly active paths can
tend to zero in the earlier entropy-efficient construction.

For comparison, allow shortfalls at finite m. Use the smallest even w
at least √(m ln m) and split the first grid equally between the two
streams, never tracking both. Each fraction is sinc(π/w)^m / 2, strictly
below 1/2 but tending to it. Only 2w states are needed. This contrast
between exact and limiting targets is specific to the stated query model.

## Use the largest remaining score

For each reachable register state s after round i, let zᵢ(s) be the
vector of backwards first-harmonic decoders, one per question. Each
modulus is at most one. At the terminal round integrate the sign against
exp(−it) and divide by 2/π. The recursion at earlier rounds is

    zᵢⱼ(s) = E[exp(−iθⱼ) zᵢ₊₁,ⱼ(next(s,θ))],

where θ is a fresh vector of independent uniform angles. Define Mᵢ as
the largest sum of moduli over states of positive probability. Then
k ≤ M₀ ≤ … ≤ Mₘ ≤ d by the task and triangle inequality.

Fix a maximising state and choose phases φⱼ aligning its decoder
coordinates with the positive real axis, arbitrarily at zeros. For
each possible next vector z define

    F_z(θ) = Σⱼ Re[exp(−i(θⱼ+φⱼ)) zⱼ].

The actual selected score has expectation Mᵢ. Each score is at most
Mᵢ₊₁. In fact Mᵢ < Mᵢ₊₁ because no one of finitely many vectors can
attain the positive maximum on a positive-measure set. Any nonzero
coordinate would have to align exactly. Thus h = Mᵢ₊₁−k is positive
even for the first step.

## What near alignment costs

For a fixed vector with score at least k+h−t, 0 < t < 1/2, each coordinate
of radius r incurs deficit r(1−cos u) ≤ t from perfect alignment. Its
probability is at most √(t/(2r)) using 1−cos u ≥ 2u²/π² on [−π,π].
At least k radii must be ≥ 1/(2d), since the first k−1 contribute at
most k−1. If t < h/2 the next radius is ≥ h/(2d) as well.

Thus the probability is at most (dt)^(k/2) √(dt/h). For t ≥ h/2 the
extra factor is at least one since d ≥ 2, so the bound holds in both
cases. Independence is used only for a **fixed** candidate, before the
controller selects one. Set

    t = (h/W²)^(1/(k+1)) / (4d).

This is below 1/2 since h ≤ d. A union bound over W candidates gives
probability at most 2^(−k−1) ≤ 1/4. Therefore the mean deficit is at
least t/2, giving

    Mᵢ₊₁ − Mᵢ ≥ h^(1/(k+1)) W^(−2/(k+1)) / (8d).

## Telescoping without losing an exponent

Write x = (Mᵢ−k)^(1/(k+1)) and y = h^(1/(k+1)). For 0 ≤ x ≤ y,

    y^(k+1) − x^(k+1) ≤ 2y (y^k − x^k).

Indeed (y−x)x^k ≤ y(y^k−x^k) for k ≥ 1. Divide the preceding drift
by 2y. Each round increases (Mᵢ−k)^(k/(k+1)) by at least
W^(−2/(k+1))/(16d). The potential never exceeds d. Consequently

    W ≥ (m/(16d²))^((k+1)/2).

The previous second-moment argument loses strength when the extra
coordinate has small amplitude. Here its radius enters just one factor
of a product of alignment probabilities.

[Lean](PhaseParity.lean) checks the surplus split and the power inequality
with the drift as a premise. The continuum argument is analytic.
[Code](peak_width.py) implements the new floor and packed schedules.
[Tests](test_peak_width.py) cover both tolerance branches, exact integer
sums and the earlier variance comparison.

## Varying the target with the horizon

The [finite shortfall calculation](WIDTH_CROSSOVER.md) resolves the
transition between these regimes. For two equal targets totalling
1 − 1/√m, the minimum width grows as m^(3/4). For total shortfall
at most 1/m it remains linear.
