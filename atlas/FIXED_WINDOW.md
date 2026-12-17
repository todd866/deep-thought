# A fixed duration changes the peak exponent

The fixed-duration upper bound is verified in [PhaseMotion.lean](PhaseMotion.lean). Write
aᵢ″ = −C sin aᵢ, C = 1 + mean cos aᵢ and V = Var(cos aᵢ).
Assume a common launch cos aᵢ(0) = 1. For each T > 0 there is a finite
K(T), independent of the population and velocities, such that

    max_[0,T] V ≤ K(T) ∫₀ᵀ V.

This first inequality does not require critical energy. At critical energy
the integral is bounded by the single-reading bound B in
[PopulationBudget](PopulationBudget.lean). The exponent 1 is optimal
for either right side at every fixed T. The constant below is conservative.
It diverges as T shrinks, as required by [SparseLaunch](SparseLaunch.lean).

## A sine cannot spend too long near zero

Subtract integer multiples of 2π so all angles start at zero. For a pair
put u = (aᵢ+aⱼ)/2 and w = (aᵢ−aⱼ)/2. Then

    cos aᵢ − cos aⱼ = −2 sin u sin w,
    u″ = −C sin u cos w,    w″ = −C cos u sin w.

Either phase q starts at zero and satisfies |q″| ≤ 2|sin q| ≤ 2|q|.
Put b = |q′(0)|, L = min(T,1/4), h = bL, A = min(1,h).
The energy E = q′²+2q² satisfies E′ ≤ 8|q q′| ≤ 3E, hence
|sin q| ≤ min(1,b exp(3T/2)/√2) ≤ M A throughout, with
M = exp(3T/2)/L. This also settles b = 0.

For b > 0 reflect q to make q′(0) positive. If H = max_[0,L] |q′|,
then |q′(t)−b| ≤ ∫₀ᵗ 2Hs ds ≤ H/16. Thus H ≤ 16b/15 and

    14b/15 ≤ q′ ≤ 16b/15.

Where |sin q| < A/16, concavity of sine on [0,π/2] puts q within
r = A/8 of a multiple of π. In the phase interval [0,16h/15] the
zero multiple costs length at most r. The number of positive multiples
whose neighborhoods intersect is at most (16h/15+r)/π ≤ 2h/5,
using π > 3 and A ≤ h. Each costs at most 2r. Pulling back by the
lower derivative bound, the bad fraction of [0,L] is at most

    (15/14) (A/(8h) + A/10) ≤ 27/112 < 1/4.

Apply this separately to u and w. Outside their two exceptional sets
there remains at least L/2 where both sine bounds hold. Consequently
the squared cosine difference has integral at least
2L(AᵤA𝓌)²/16⁴ and maximum at most 4M⁴(AᵤA𝓌)². If either initial
speed vanishes the difference is identically zero. Summing over ordered
pairs and dividing by 2n² proves the claim with K(T) = 2(16M)⁴/L.
For T ≤ 1/4 use |q| ≤ 16h/15 instead, giving M = 16/15 and K(T) = O(1/T).

## One stationary block rules out every larger exponent

Take n−1 identical moving blocks and one stationary block. Write δ = 1/n,
p = 1−δ. Set a(0) = 0 and a′ = C/√p with C = 2−p+p cos a.
Differentiation gives a″ = −C sin a, and mean squared speed is C².
The smooth positive bounded speed gives a global solution.
For any fixed T choose n large enough that T√(δ/p) < π/2. Then on [0,T]

    tan(a/2) = tan(t√(δ/p))/√δ,
    2/C(t) = 1 + (p/δ) sin²(t√(δ/p)),
    V(t) = δp(1−cos a(t))².

These follow by substituting the half-angle variable into the scalar law.
At T, V(T)/δ tends to (2T²/(1+T²))² > 0. Meanwhile ∫₀ᵀ V ≤ 4δT,
and for the exact reading the observed bound satisfies

    B/δ = min(4T,1/T) [T²−(p/δ) sin²(T√(δ/p))]/δ
        → min(4T,1/T) T⁴/3.

Thus α > 1 fails even allowing the prefactor to depend on T. Zero error
is included in a guarantee uniform over measurement errors. This says
nothing about a fixed nonzero noise floor. No individual orientation or
single outlier is recovered from the collective measurement.

## Consequence for the choice of observable

Over 0 < T ≤ 1/4 one may take the same constant 2(16·16/15)⁴
for peak versus **time-averaged** variance. More generally, on any
bounded range 0 < T ≤ H the displayed bounds give a constant depending
only on H for this comparison. The 2/3 obstruction for the **integral**
allows shrinking windows. Dividing by T changes the exponent question.
The short-window constant is large and should not be used as an estimate
of typical disagreement. For small populations the earlier nonlinear bound
may be more useful at a given noise level.

## Verification scope

[FixedWindow.lean](FixedWindow.lean) checks the trigonometric factorization,
both acceleration bounds, the ordered-pair identity and the implication
from a pairwise integral bound to the population inequality. The first scalar
argument and the exact trigonometric asymptotics are paper derivations. The second
scalar argument below supplies the formal upper bound.
[Tests](test_fixed_window.py) check the exceptional-set count, the
stationary-minority formulas and the failure of the earlier sparse family
to give a small observation bound at T = 1.

## A second proof of simultaneous activity

[PhaseOverlap.lean](PhaseOverlap.lean) avoids counting exceptional intervals.
Here use a shorter initial segment L = min(T,1/16). Rescale to s ∈ [0,1]
and reflect each phase if necessary. For h = L|q′(0)| > 0, the earlier
velocity argument gives a relative change at most L²/(1−L²) ≤ 1/255.
The Lean theorem takes the weaker bounds 0.99h ≤ dq/ds ≤ 1.01h as
hypotheses. It does not assume that the two phases have comparable speeds.

With A = min(1,h), construct a function F starting at zero such that

    F(1) ≥ 0.51,    0 ≤ F′ ≤ 1,    A² F′ ≤ 400 sin² q.

For h ≤ 9/4 take F′ = (2s−s²)². Here q ≤ 2.3 and sin q ≥ q/8.
For h ≥ 9/4 take F = G(q)/(1.01h), where

    G(x) = 11x/16 − sin x cos x (cos⁴ x/6 + 5 cos² x/24 + 5/16).

Differentiation gives G′ = 1−cos⁶ x. The oscillating term has magnitude
at most 11/32, enough to guarantee F(1) ≥ 0.51. For two such functions
F,H the elementary inequality F′+H′−1 ≤ F′H′ gives

    Aᵤ² A𝓌² ≤ 8,000,000 ∫₀¹ sin² u(s) sin² w(s) ds.

Lean checks the last comparison by applying the mean value theorem to a
difference of primitives.

## From the equations to the verified bound

[PhaseMotion.lean](PhaseMotion.lean) supplies the velocity condition on
L = min(T,1/32) directly from |q″| ≤ 2|q|. The energy estimate gives
|q′(t)| ≤ 2|q′(0)| over this segment. Two mean value estimates then give
|q′(t)−q′(0)| ≤ 4t²|q′(0)|. Reflection handles negative initial velocities.
Zero initial velocity forces q to remain zero by the same energy estimate.

With A = min(1,L|q′(0)|), the mean value theorem on [0,x] gives

    sin² q(x) ≤ exp(3T) (T/L)² A²,   0 ≤ x ≤ T.

Rescaling the initial integral, extending it by nonnegativity and summing
the pair inequalities gives the Lean constant

    K(T) = 8,000,000 exp(6T) (T/L)⁴ / L.

The theorem `population` assumes only n > 0, the stated equations,
C(0) = 2 and a positive duration. Subtracting each initial angle preserves
its cosine and sine, so no chosen representative of a full turn is needed.
The theorem `observation` also assumes critical energy and an absolute
error bound on the terminal observation. For short windows T ≤ 1/32
the time-average prefactor is 8,000,000 exp(6T). This is a scaling
result. The verified constant is too large for many practical error bars.
## Verified optimality at each fixed duration

[StationaryMinority.lean](StationaryMinority.lean) uses a comparison argument
that avoids asymptotic expansions. Write r = √(n/(n−1)). The moving angle
solves a′ = r C, with C = 1 + cos a + (1−cos a)/n. This is a global
solution because the angular speed is positive and bounded. One stationary
block contributes exactly zero acceleration, and the mean squared speed
is C². Every block starts at zero.

The moving speed differs from 1 + cos a by at most 6/n. Grönwall's
inequality against 2 atan t and the Lipschitz bound for cosine give

    2/(1+T²) ≤ C(T) ≤ 2/(1+T²) + 6 exp(T)/n.

Fix T > 0 and d = T²/(1+T²). Once 6 exp(T)/n ≤ d, the stationary
block differs from the mean cosine by at least d. Hence V(T) ≥ d²/n.
For the exact terminal reading the formal bound is

    ∫₀ᵀ V ≤ B ≤ 24 T (1+T²)² exp(T)/n.

For every K > 0 and α > 1 the theorem `sharp` chooses a population
large enough that K B^α and K (∫₀ᵀ V)^α both fall strictly below
V(T) on the same trajectory. The duration is fixed before choosing n.
This rules out improving the power with a population-independent
prefactor, even if that prefactor depends on T. It leaves the best
linear prefactor open.
