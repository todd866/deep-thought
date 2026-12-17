# An error floor even with an unlimited observation window

Consider the normalized finite oscillator model in [Speed moments](SPEED_MOMENTS.md).
All angles start at zero. The empirical law μ of absolute starting speeds
has second moment 4. The instrument returns a function y with pointwise
error at most ε from C, with no stochastic assumptions. Measure recovery
error by W₂, the minimum root mean square speed mismatch over couplings.

**For every ε > 0 the minimax error is exactly 2**, even observing all
real times, if estimates may be arbitrary probability laws with finite
second moment. Requiring estimates themselves to have second moment 4
raises the minimax error to √8. Population size is unrestricted and
unreported. There is no common upper bound on individual speeds.

## A common record

For n ≥ 4 take one moving member at speed a = 2√n, all others at rest.
The global trajectory in SparseLaunch.sparsePath has

    μ_n = (1−1/n) δ₀ + (1/n) δ_a
    C_n(t) = 2 − (1−cos x_n(t))/n.

Hence y ≡ 2 is compatible with every n ≥ 2/ε in this family. On the other
hand, one reading y(t) with 2−y(t) > ε excludes every such one-mover
population with n > 2/(2−y(t)−ε). More generally the moving fraction is
at least (2−y(t)−ε)/2 because initially stationary members remain at
zero by uniqueness. A small signal alone cannot certify low kinetic energy.

For k ≥ n put b = 2√k. A coupling is specified by the mass q paired at
(a,b). Its squared cost is

    (4/a²−q)a² + (4/b²−q)b² + q(a−b)².

The feasible maximum q = 4/b² minimises this, giving W₂² = 8(1−√(n/k)).
Taking k = 4n gives W₂ = 2. Taking k/n arbitrarily large approaches √8,
the diameter bound from nonnegative speeds and the two second moments.
Replication to size k when n divides k preserves both laws and traces.
So even known equal population sizes permit this pairwise ambiguity
as sizes grow. This last statement alone does not prove a minimax
constant for any one fixed size.

## Why the whole family matters

Fix any estimate ν at the common record y ≡ 2. Let X have law μ_n and Y
have law ν in any coupling. For any L > 0,

    E[XY] ≤ 2L/√n + 2√(E[Y² 1_{Y>L}]).

The first term uses E[X] = 2/√n and the second uses Cauchy–Schwarz.
First send n to infinity and then L to infinity. The bound is uniform
over couplings, so W₂²(μ_n,ν) tends to 4 + E[Y²]. This gives the two
lower bounds. The constant estimate δ₀ attains error 2. If estimates
must have second moment 4, any fixed admissible law has error at most
√8 by nonnegativity. These are worst-case statements over deterministic
bounded errors. Exact data, bounded speeds, or a specified noise process
change the question.

The family converges weakly to rest while its second moment stays 4.
The missing hypothesis for this mechanism is uniform control of the
energy in the speed tails. A speed cap rules out this example without
by itself furnishing an explicit reconstruction algorithm.

## Scope

SparseLaunch.lean verifies the global sparse witness, band, pairwise
readout inequality and cost minimisation given the upper constraint on q.
The coupling interpretation and minimax proof here are analytic.

## Reporting population size does not improve the uniform constants

Allow the estimator to see N and take the worst case over all N.
Choose an integer B ≥ 2, a count M ≥ 2, and n₀ ≥ max(4,2/ε).
Use the M sizes n_i = n₀ B^(2i) for i from 0 through M−1.
Replicate each to the same N = n_(M−1). The entire input (N,y) agrees.

Couple each X_i to a single estimate Y with squared cost arbitrarily
close to optimal for that pair. Such a joint law exists by sampling
the binary X_i independently conditional on Y using the individual
couplings. For i < j, E[X_i X_j] ≤ 4 B^(i−j) ≤ 4/B, since joint
nonzero mass cannot exceed 1/n_j. Thus the mean Z of the M variables
satisfies E[Z²] ≤ 4/M + 4/B = h. Average squared error is

    4 + E[Y²] − 2 E[ZY] ≥ 4 + E[Y²] − 2√(h E[Y²]).

This is at least 4−h in general and 8−4√h under the energy constraint.
Let coupling slack vanish and then send M and B to infinity. The same
upper bounds still apply. This finite construction also shows why
knowing N can help at a particular size while failing uniformly.
