# Forgetting the starting phase can still require the entire clock

A clock has M ≥ 2 phases. At each update it advances one phase modulo M
with probability q, otherwise it redraws a uniform phase. At each reading
it reports whether the phase is zero, with independent flip probability p.
All redraws, update choices and flips are fresh and independent.

**Result.** For 0 < q < 1 and p ≠ 1/2 the minimum number of states needed
to reproduce arbitrarily long records at any fixed total variation error
below one is M. This holds for any initial phase law. Even if a different
smaller generator is chosen for each length, its distance tends to one
exponentially. Candidates are autonomous finite generators with a fixed
joint output and successor kernel as in [Phase Run](PHASE_RUN.md).

The starting phase's influence is at most q^k after k updates by coupling
at the first redraw. The lower bound measures the memory needed to keep
producing the temporal relationships, even after the origin is forgotten.

## A finite witness

Write X for the observed bit, c = 1−2p and μ = p+c/M. With uniform
starting phase the covariance at positive lag k is

    Cov(X₀,Xₖ) = c² q^k (M 1[M divides k] − 1) / M².

Any intervening redraw makes the endpoints independent. Without a redraw
the two marker events coincide or are disjoint. Independent flips multiply
the covariance by c².

Cut between readings 0 and 1. For a given candidate with r < M states,
let xⱼ(s) be the expected value of q^(M−j) Xⱼ conditional on starting
the future in state s, for j = 1,…,M. Choose a nonzero vector v satisfying

    Σ vⱼ = 0,       Σ vⱼ xⱼ(s) = C for all s.

There are only r homogeneous constraints after taking differences against
one reference state. Normalise Σ |vⱼ| = 1. Choose h with maximum absolute
coefficient, reverse the sign of v and C if needed so vₕ ≥ 1/M, and set
i = M−h. Define

    F = Σ vⱼ q^(M−j) Xⱼ,       S = (X₋ᵢ − μ)(F − C).

The range of F has width at most one and contains C in its convex hull.
Thus |S| ≤ 1. Under the candidate the conditional mean of F given the
cut state and past is C. Consequently S has expectation zero from every
initial law. For the stationary target the constant drops out and

    E S = Σ vⱼ q^(M−j) Cov(X₋ᵢ,Xⱼ)
        = c² q^(M+i) vₕ / M ≥ d = c² q^(2M−1) / M².

The equalising weights remove the lag dependence of the attenuation.
The common term cancels and only lag M survives. The test depends on the
candidate, which is sufficient for a uniform lower bound on distance.
It is not a single classifier for unknown devices.

## From one trial to a long record

Discard B initial readings in each trial with 4q^B ≤ d. Then use 2M
readings indexed from 1−M through M. Even conditional on all previous
trial outcomes, the phase law after B updates has a uniform component
of weight at least 1−q^B. Hence the target score mean is at least
d−2q^B ≥ d/2. The candidate mean remains zero. Randomly pass the trial
with probability (1+S)/2 using independent test randomness.

For n disjoint trials the [adaptive comparison](NOISY_RUN.md) bounds
the raw-record distance below by the largest upper-tail gap between
Bin(n,a) and Bin(n,b), where a = 1/2+d/4 and b = 1/2. Their likelihood
ratio increases with the count, so this gap equals their total variation.
Bounding each minimum by the geometric mean and expanding gives

    TV ≥ 1 − (√(ab) + √((1−a)(1−b)))^n.

The base is strictly below one by strict Cauchy–Schwarz. Take
n = floor(record length / (B+2M)). For M = 5, q = 4/5 and p = 1/10,
B = 32 suffices. Each 42-reading trial gives a guaranteed pass gap of
1048576/1220703125, about 0.000859. The certificate is conservative.
It gives no claim of practical separation in a short experiment.

M states always suffice by direct simulation. At q = 1 use the
[periodic sensor result](NOISY_RUN.md). At p = 1/2 one state suffices.
At q = 0 a uniform start gives independent identical readings. With a
nonuniform start the first reading may require a separate initial state.

## Evidence

[Lean](ResetRun.lean) checks the constant contrast, peak coefficient,
matched sum and noise margin. [Audit](check-reset-run.sh). The covariance,
conditioning and distance arguments are on paper. [Exact tests](test_reset_run.py)
propagate pair probabilities, enumerate small integer contrasts, check the
discard length and cover endpoint cases. [Calculator](reset_run.py).

[Record Rank](RECORD_RANK.md) gives a single observable test against all smaller generators.
