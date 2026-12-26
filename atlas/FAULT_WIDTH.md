# Recognising a memory can take fewer cells than using it

Use the [observation experiment](FAULT_TIME.md). The unknown population
is one of two known candidates matching all error laws through order d ≥ 1.
At each independent tick the observer can read h error signs from one
shared regime. The deadline t is fixed, with error ≤ 1/3 on either law.

**For h > d, the fastest achievable log(1+t) over such pairs is
Θ(1 + d²/h).** For h ≤ d no deadline works. A single pair per d attains
the upper rate simultaneously for all widths. It also attains the sharper
Θ(16^d) time at h = d+1 and has the [robust failure margin](FAULT_ORDER.md).

Consequently bounded observation time first becomes possible at quadratic
width. In the very same example, using B to perform the balanced history
task requires quartic width. Recognition uses a known distinguishing
feature of the two candidates. It gives no test for arbitrary unknown
populations, and the feature need not be responsible for memory.

## Lower bound for every pair

Write z = cos θ. Collect square roots of the conditional pattern
probabilities in the real unit vector

    v(θ) = (cos(θ/2), sin(θ/2)) tensor-powered h times.

For 0 ≤ θ ≤ π/2 its coordinates are nonnegative. In the orthonormal
complex basis (1,±i)/√2 each factor has coefficients exp(∓iθ/2)/√2.
Keep only tensor terms whose signs sum to S with |S| ≤ d, giving w.
Orthogonality makes the squared discarded norm exactly

    τ = Pr(|S| > d) ≤ 2 exp(−d²/(2h))

for h independent fair signs. The bound follows by applying Markov to
exp(λS), using cosh λ ≤ exp(λ²/2) and λ = d/h on each tail.

For every original coordinate s, |w_s|² is a trigonometric polynomial
with integer frequencies of magnitude ≤ d. Differences of retained S
values are even and bounded by 2d. Reflection θ ↦ −θ swaps the two
basis vectors in each factor under the coordinate reflection
diag(1,−1), preserving the cutoff. Thus w_s changes at most by a sign
and |w_s|² is even. The cosine recurrence makes it a polynomial of
degree ≤ d in z. Its expectation b_s is common to both populations.

If P is the full pattern law under either population, the reverse
triangle inequality for the two scalar functions in L² of that law's
bias distribution gives

    Σ_s (√P_s − √b_s)² ≤ E Σ_s |v_s − w_s|² = τ.

The common vector b need not have unit mass. Squared root-distance
between the two pattern laws is at most 4τ. By the [affinity argument](FAULT_TIME.md)
even an adaptive observer needs 1/9 ≤ 4tτ, hence

    exp(d²/(2h)) ≤ 72t.

Together with t ≥ 1 this proves the uniform logarithmic lower bound.
The complex basis is an analysis tool for a classical channel.

## One fixed pair that works at every width

Set m = d+1. On each side mix these laws with the stated weights.

| Weight | Component |
|---|---|
| 19/20 | Original [fourth-power twins](FAULT_ORDER.md) |
| 3/2000 | J/m for J binomial(m,1/2) conditioned on even or odd parity |
| 1/2000 | Alternating polygon laws from [the time construction](FAULT_TIME.md) |
| 6/125 | Zero bias |

The grid components agree below degree m by the vanishing mth finite
difference of lower polynomials. Both grid and polygon means are 1/2,
so the final mean is 1/50. A still puts over 4/5 at zero, while at
width 4·201²d⁴ B has majority contrast at least 19/40 as before.

Orient the grid to reinforce the original difference in E cos(πmZ).
Its two conditional means are +1 and −1. Next orient the polygon to
reinforce the mth moment difference of the mixture so far. This can
reduce the cosine gap by at most 2/2000. Thus the same pair satisfies

    |Δ E cos(πmZ)| ≥ 1/500,     |Δ E Z^m| ≥ 4^(−d)/2000.

Ties may be broken either way. For m ≤ h < 32m use the first m signs'
parity. The midpoint test needs at most 12·2000²·16^d ticks. Here
d < 64d²/h, so this suffices for the logarithmic rate.

## Reading the oscillation with a hard cap

For h ≥ 32m set λ = h/2 and choose u with sin u = πm/λ in (0,1)
and cos u positive. Draw L from Poisson(λ) independently. Return zero
if L > h. Otherwise return cos(u times the sum of the first L signs).
Averaging over L for the observed vector also works and saves randomness.

Without the cap, the conditional expectation is the real part of

    exp(λ(cos u + i z sin u − 1)) = R exp(iπmz),
    R = exp(−λ(1−cos u)) ≥ exp(−20m²/h).

This uses 1−cos u ≤ sin²u. The cap changes either expectation by at
most Pr(L > h) ≤ exp(−h/6), using E 2^L = exp(λ) and log 2 ≥ 2/3.
Since h ≥ 64 and m/h ≤ 1/32, twice this error is at most R/1000
(1/6−20/1024 > 1/8 and exp(8) > 2000). The remaining gap is at
least R/1000. Scores are in [−1,1], so by the sample-mean variance
bound a midpoint decision needs at most

    ceil(12·10⁶ exp(40m²/h)) ticks.

These constants bound existence and are loose. All widths count
simultaneous access to a single regime, even if its signs are read
sequentially. Independent regime draws define the ticks.

## Scope of checks

[Lean](FaultWidth.lean) checks root-distance combination, deadline
algebra, sign choice, mixture mean and the capped score gap. [Audit](check-fault-width.sh). The frequency
projection, probabilistic bounds and asymptotics are paper proofs.
[Code](fault_width.py) provides exact moments for both orientations
and a floating-point averaged score. [Tests](test_fault_width.py)
check moment identities, small-panel distances and capped scores.

[Worst-case recognition](FAULT_AUDIT.md) can require quartic total readings even with adaptive access and two known candidate laws.
