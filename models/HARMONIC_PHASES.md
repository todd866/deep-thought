# Phase lists for robust harmonic measurements

For ε = 4^(−m), the largest order of per-query adversarial threshold
error compatible with polynomially many deterministic binary probes of
the [harmonic cube](SQUARE_COVER.md#reading-the-cube-one-comparison-at-a-time)
is **ε√(log m / m)**. In fact m² + o(m²) answers suffice for a small
constant times this tolerance. This is an existence result with exact
phases, unrestricted offline design and unrestricted decoding. Logarithms
below are natural. The asymptotic claim is for large m.

The [hidden-tail argument](SQUARE_COVER.md#what-a-short-transcript-can-conceal)
gives the upper limit on tolerable error for any polynomial budget.
Here is the converse.

## A common list for every coefficient vector

For d ≥ 2 put r = √(log d / (14d)). There is a list U of
O(d^(3/2) log d) angles such that for every real vector a,

    max over u in U of |F(u)| ≥ (r/16) Σ |a_j|,
    F(u) = Σ_{j=0}^{d−1} a_j sin(2^j u).

Normalize Σ |a_j| = 1. Use uniform angle measure and write v = E F²
= Σ a_j²/2. Let A be the event |F| ≥ r/8. We show its probability
is at least 1/(4096√d), uniformly in a.

**Large variance, v ≥ r².** The fourth moment is at most 3(Σ a_j²)².
Indeed write F = a₀ sin u + G(2u). Terms with odd powers of sin u
integrate to zero by translation by π. The mixed term contributes at
most 6a₀² E G² ≤ 6a₀² Σ_{j>0} a_j², giving the claim by induction.
On A the integral of F² is at least v/2. Cauchy–Schwarz gives
(v/2)² ≤ 12v² P(A), hence P(A) ≥ 1/48.

**Small variance, v < r².** Choose the parity J carrying at least half
the absolute coefficient mass. Form the nonnegative trigonometric product

    R(u) = ∏_{j in J} (1+r sign(a_j) sin(2^j u)).

Take the sign of zero as +1. The selected frequencies grow by a factor
of four. No nonempty signed subset sums to zero, since the largest
term exceeds the sum of all smaller ones. A signed subset can sum to
±2^i only as the singleton i. In fact its least index must be i by
divisibility by two, and adding a larger selected term would change
the sum by a nonzero multiple of 4·2^i. Thus E R = 1 and
E RF = (r/2) Σ_{j in J}|a_j| ≥ r/4.

For |x| ≤ 1, (1+rx)^4 ≤ 1+7r²+4r(1+r²)x. The right side is
nonnegative. Multiply the majorants over J. Each nonconstant term
in the expansion selects one sine from each index of a nonempty subset
of J. Writing each sine as a difference of complex exponentials gives
only nonzero frequencies by the signed-subset property above. Every
such term therefore averages to zero, regardless of its scalar sign.
Only the constant product (1+7r²)^|J| survives. Consequently
E R⁴ ≤ (1+7r²)^d ≤ exp(7dr²) = √d. The integral of RF on A is
at least r/8. Twice applying Cauchy–Schwarz gives

    (r/8)² ≤ v E[R² 1_A],
    (E[R² 1_A])² ≤ E[R⁴] P(A).

This proves the stated probability bound.

**One list.** A maximal r/16-separated subset of the unit ℓ¹ sphere
has at most (1+32/r)^d elements by disjoint radius-r/32 balls, and
covers the sphere at radius r/16. Draw

    ceil(4096√d (1+d log(1+32/r)))

independent uniform phases. The union bound on missing any net point
is at most exp(−1). Fix a successful list before observing the signal.
Each evaluation changes by at most the ℓ¹ perturbation, proving the
claim. The random draw proves deterministic existence. It does not
supply an efficient certificate for a particular list.

## From phases to comparison bits

Take M = 2m, d = M−1, δ = εr/1024. The omitted coefficient tail after
M sums to 4^(−M)/3 ≤ δ for all sufficiently large m. First run the
[bounded-error dyadic protocol](SQUARE_COVER.md#how-precisely-must-a-comparison-be-set)
at m₀ = m−ceil(log₄(m+1))−1. Its error ε₀ = 4^(−m₀) lies between
4(m+1)ε and 16(m+1)ε. Its allowed threshold error ε₀/(3072(m₀+1))
exceeds δ. This costs m² + O(m log m) probes.

For each u in U choose t = u/4 or u/4+π/2 with |sin t| ≥ 1/√2.
Also use π/2 and 3π/4. At every such phase start from the coarse
prediction and radius ε₀. Bisect until the nominal radius is at most
δ. The actual error is at most 2δ by the noisy bisection invariant.
Each phase costs O(log m) bits, for O(m^(3/2) log² m) additional bits.

Choose any prefix through M in the coefficient box whose predicted
amplitudes differ from the refined readings by at most 3δ. These are
linear constraints. The true prefix is feasible. Any two feasible
prefixes differ in waveform by at most 6δ at each chosen phase.
At π/2 this bounds the coefficient-zero difference by 6δ. At 3π/4
all harmonics above index one vanish, so the index-one difference is
at most (√2+1)6δ ≤ 15δ. Removing these two terms after dividing by
the carrier leaves |F(u)| ≤ 33δ for the differences at indices 2
through M. Thus their absolute sum is at most 528δ/r. Setting the
remaining tail to zero gives uniform error at most

    528δ/r + 21δ + δ < ε.

The near-optimal leading query count hides a large constant, a potentially
expensive search for the phase list and a real-arithmetic feasibility
problem. The explicit [two-grid decoder](observer_frame.py) retains a
smaller tolerance and has no such phase search.

## Finite design and verification scope

The uniform measure can instead be uniform on 2^(d+2) equally spaced
angles. The trigonometric polynomials F², F⁴, R, RF and R⁴ and the
product majorant all have degree strictly below this grid size. Thus
their averages are unchanged, by summing roots of unity. Only these
moments need transfer. Apply the event inequalities anew on the grid,
without assuming that indicator functions have exact quadrature.

In principle enumerate lists of the displayed size on this finite grid.
For each orthant minimize max |F(u)| over its unit ℓ¹ simplex, using
a linear program with algebraic coefficients. A rational acceptance
threshold strictly between r/32 and r/16 avoids comparing algebraic
optima with r. A successful list exists, and halving δ in the decoder
absorbs this relaxed certificate. This exhaustive route has no practical
runtime guarantee.

[Lean](ObserverRiesz.lean) verifies the fourth-power majorant, both
scalar moment implications and transfer from a nearby vector. The
integral identities, common-list argument and decoder analysis are on
paper. [Exact tests](test_observer_riesz.py) enumerate signed frequency
relations for both parities through d = 18 and check fourth moments
for selected integer vectors through d = 6. A smaller list with a sharper probability bound
is certified below.

## Private randomness and an explicit finite certificate

**Lower bound for private coins.** Consider an adaptive observer using
a bounded number of fair random bits, at most B comparisons, and a
failure guarantee η < 1/2 on every fixed input under every permitted
threshold shift. Pad unused coins. Run the observer on the baseline
2 sin t, obtaining one path for each seed. Apply the sign construction
to the concatenation of all paths, with d = m−1, m ≥ 10, a = 9ε/d
and λ = δ/(da²) for δ > 0. One vector of signs works across the seeds.
A path is exposed if some sampled deviation exceeds δ in magnitude.
Each exposed path contributes at least exp(λδ)/2 to the hyperbolic
cosine sum. Dividing by the seed count shows that the exposed fraction
is at most 2B exp(−d(δ/ε)²/162).

Use the two fixed opposite perturbations with those signs. In each
world choose the threshold shift to equal the signed deviation clipped
to [−δ,δ] at the requested phase. This is a fixed function of phase
chosen before the coins are drawn. For every unexposed seed both
worlds follow its baseline path and give the same output. By the
cancellation bound they require incompatible reconstructions. Their
two failure probabilities therefore sum to at least the unexposed
fraction. Consequently

    B ≥ (1−2η) exp(d(δ/ε)²/162) / 2.

This uses worst-case errors that may depend on the input and phase.
It does not bound independent random hardware noise in the same way.

**Randomized construction.** The finite-grid proof also gives an
observer that skips exhaustive selection with a controlled failure
probability. Use r = 2^(−q) with the smallest nonnegative q satisfying
28d ≤ floor(log₂ d) 4^q. This retains the same order and ensures
14dr² ≤ log d. Split the variance cases at r²/32. The large case
still has at least half its variance on A. In the small case the
tilted second moment on A is now at least 1/2, so P(A) ≥ 1/(4√d).
Use K = max(48, 4 ceil(√d)). Draw K[d(6+q)+b] independent uniform
(d+2)-bit grid indices. Since log(1+32/r) ≤ 6+q, the net failure
probability is at most exp(−b) ≤ 2^(−b). The list is common to all
inputs and admissible errors on success. The bound assumes uniform
independent draws. A fixed pseudorandom seed needs its own check.

**Certificate at m = 12.** With b = 20, d = 23, r = 1/16 and Python
Random(42).getrandbits, the [generator](observer_random_phase.py)
produces 12000 phases plus two separate calibration probes. For the
12000 phases the following deterministic check gives

    max |F(u)|² ≥ (42056722049 / 4630511616000) (Σ |a_j|)².

Quantize each harmonic turn into 1024 cells. Evaluate sine at the
cell midpoint reduced to [−π,π] with π replaced by 3.14159, using
the degree-18 Taylor polynomial rounded to the nearest 1/4096.
The uniform entry error is below 1/256 since

    π/1024 + 0.00001 + 3.142^19/19! + 1/8192 < 1/256.

Each entry of the mean Gram matrix therefore changes by at most
2/256+1/256². In the approximate matrix take the minimum diagonal
minus absolute off-diagonal row sum. This lower bounds the quadratic
form on unit Euclidean vectors by 2|xy| ≤ x²+y². Divide by d using
(Σ |a_j|)² ≤ d Σ a_j², then subtract the entry error bound. The
maximum squared evaluation dominates its mean, proving the certificate.
This simple check can become inconclusive in higher dimensions.

[Lean](ObserverRandom.lean) verifies the common-sign count and improved
small-variance implication. The clipping argument, probability bounds
and certificate derivation are written proofs. [Tests](test_observer_random_phase.py)
recompute the certificate with rational arithmetic, reject a degenerate
design by returning zero and check list budgets through m = 512. This
validates the phase design. An end-to-end benchmark follows.

## A projection decoder and an end-to-end check

The exact feasibility step can be relaxed. Let n = M+1. Each refined
measurement gives a row of n numbers sin(t) sin(2^j t), and a target
with the known carrier 2 sin t removed. The true prefix is within 3δ
of every target. Start with the coarse coefficients padded with zeros.
For any row with absolute residual above 4δ, orient the row and target
so the residual is positive. Subtract a times that row from the current
vector, where a = (residual − 3δ) / squared row norm. Stop after a
complete pass with no violations. The output is a waveform estimate,
so individual estimated coefficients need not lie inside the prior box.

Each correction reduces squared distance to the true prefix by at least
δ²/n. Indeed for current coefficient error x and oriented row w,

    δ < a ‖w‖² ≤ ⟨w,x⟩,      ‖w‖² ≤ n.

Expand ‖x−aw‖² and telescope. Each initial coordinate error is at most
ε₀ by the coarse recovery induction and geometric tail. Thus at most
n²(ε₀/δ)² corrections are needed, polynomial in m. This counts exact
real operations, with no claim about bit complexity. [Lean](ObserverProjection.lean)
checks the descent and telescoping inequalities.

Comparing an accepted estimate against the true prefix now costs 7δ
per sampled amplitude. The first two coefficient errors are bounded by
7δ and 17δ. For the high terms, division by the carrier and removal
of those two coefficients gives an evaluation error at most
(7√2+24)δ < 34δ. Therefore total uniform error is at most
544δ/r + 25δ < ε including the omitted tail, on a successful phase list.

The [numerical decoder](observer_projection.py) uses the certified
m = 12 schedule, 180 coarse queries at m₀ = 9 and 20 comparisons at
each of 12002 phases, totaling 240220 Boolean answers per run. The
detector computes its signal separately using signed phase reduction.
It changes thresholds by ±δ. The table reports the sum of absolute
coefficient errors including omitted test coefficients, divided by
ε = 2^(−24). This upper bounds uniform error for each finite test input.

| Signal and threshold shift | Corrections | Sweeps including final check | Error / ε |
|---|---:|---:|---:|
| Alternating box endpoints, against each answer | 481 | 2 | 0.0003244 |
| Zero coefficients, negative | 1403 | 5 | 0.0009666 |
| Seeded mixed coefficients, alternating | 2106 | 4 | 0.0006165 |
| Alternating hidden tail, positive | 1335 | 3 | 0.0009953 |

Run `python3 -B -m models.test_observer_projection` for the table.
The [tests](test_observer_projection.py) also force inconsistent readings
and require failure at the sweep limit. Floating-point simulations use
a 200-sweep cap, without an interval certificate for rounding. The
proof uses exact arithmetic and no cap. The four runs demonstrate
feasibility at this dimension and do not estimate worst-case accuracy.

## Compact certified design at m = 12

A direct inverse replaces the long schedule at this particular size.
Keep ε = 2^(−24), coefficients 0 through 24, and a tail bound
T = 4^(−24)/3. The [compact decoder](observer_compact.py) uses **850
comparisons at 25 phases** with total adversarial threshold drift at
most ε/64. The earlier projection experiment used 240220 comparisons
at ε/16384 drift. These are two sufficient designs. Their ratio does
not measure an optimal speedup or settle the asymptotic design problem.

In turns, probe 1/4, 3/8 and 1/4+j/188 for j = 1,…,23. The first two
isolate the low coefficients in succession. On the remaining phases
the high harmonics are sine columns at frequencies 2^i modulo 47.
The first 23 powers occupy distinct residue pairs up to sign. Reflection
of the other half of the grid just negates these sine rows. The actual
certificate checks the whole matrix directly, including carrier factors.

At each phase bisect from [−4,4] for 34 responses. The nominal radius
is ε/256 and the earlier noisy-bisection invariant adds at most ε/64.
Let A be the computed matrix with entries approximating
sin(t) sin(2^j t), and C the proposed inverse. Subtract the computed
carrier 2 sin(t) from each reading and apply C to the residuals.

**Arithmetic certificate.** The only floating-point step proposes C.
Round its entries to multiples of 2^(−52) and check them from scratch
using rational arithmetic. Machin's identity for π and the alternating
series for arctangent give the stated PI_ERROR in the implementation
after 16 terms and rounding. Reduce each exact turn to [−1/2,1/2].
The degree-32 sine polynomial has remainder at most 4^33/33! at the
computed angles. Including π error and rounding gives sine error
u ≤ 2^(−56). The product error is at most 3u. Coefficient mass ≤ 4/3
and the carrier subtraction therefore add at most 6u per row.

For the true prefix a, the coefficient error is C r + (CA−I)a where
each residual r has magnitude at most ε/64 + ε/256 + T + 6u.
[Lean](ObserverCompact.lean) checks product error and the finite sum
inequality. The rational checker evaluates the following bound on
uniform waveform error and rejects the inverse if the bound exceeds ε.

    (Σ |C_ij|)(ε/64 + ε/256 + T + 6u) + Σ |(CA−I)_ij| 4^(−j) + T

The observed gain was 42.0041, the weighted defect below 6.04·10^(−15)
and the bound below 0.821ε. The bound applies to all admissible inputs
under the exact-phase model. It relies on the written trigonometric
error analysis and the rational implementation, outside Lean.

[Tests](test_observer_compact.py) repeat the four benchmark signals with
the larger threshold allowance, reserving 6u for simulated sine errors.
The sums of absolute coefficient errors divided by ε were 0.1622,
0.0345, 0.1432 and 0.0586 respectively in the order of the preceding
table. The checker also rejects a zero inverse. Run
`python3 -B -m models.test_observer_compact` to reproduce the figures.

## Exact dyadic clock width

Let the available phases be integer multiples of 2^(−b) turns from
the fixed phase origin. For m ≥ 2 the minimum b for uniform error
ε = 4^(−m) is **m+2** under ideal comparisons. The upper bound follows
from the [binary observer](SQUARE_COVER.md#reading-the-cube-one-comparison-at-a-time).
The lower bound holds even for exact amplitude readout at every tick.

Add or subtract ε times the following deviation from 2 sin t,

    sin t [sin(2^m t) + sin(2^(m+1) t)/4].

Both coefficients fit their allowed intervals. At every (m+1)-bit
tick both harmonics vanish, including all coarser dyadic ticks. Yet
at t = π/2 + π/(3·2^m) the deviation is
cos(π/(3·2^m))·5√3/8 > 1. The pair therefore requires incompatible
reconstructions. [Lean](ObserverTicks.lean) proves both the vanishing
and the strict off-grid inequality. The result concerns a fixed-origin
dyadic grid. An adjustable origin or another grid changes the question.

### Thirteen phases at m = 12

The [triangular decoder](observer_ticks.py) uses the minimum 14-bit
clock. It asks 33,31,…,9 questions respectively at the 13 earlier
dyadic phases for a total of 273. The following error budgets apply
simultaneously, including worst-case changes from one comparison to
the next.

- Threshold drift at most ε/64 in amplitude.
- Rounding to the nearest multiple of 2^(−36) in amplitude.
- Timing jitter at most ε/4096 radians around each nominal tick.

At phase i every harmonic above i vanishes exactly at the nominal
time. Jitter on the entire waveform costs at most 16/3 times the
angular error by [the speed bound](ObserverPrecision.lean). Add this
to drift and half the rounding step to get the comparison uncertainty η.
Use the preceding rational sine enclosure with model error μ = 6u.
Let A be the resulting lower triangular measurement matrix, through
index 12. All diagonal entries are nonzero. At row i predict from
the previously decoded coefficients and the known carrier. The initial
search radius is

    R_i = 4^(−i) + μ + Σ_{j<i} |A_ij| e_j.

Here e_j bounds the previous coefficient error. The diagonal term
is bounded using the true sine factors. The earlier bisection invariant
gives measurement error R_i/2^b_i + η after b_i questions. Choose
b_i minimal to make the first term at most ε/256. Solve the triangular
equations, keeping the residual uncertainty at each row. The checker
computes the inverse over the rationals and uses

    e_i = Σ_{j≤i} |(A⁻¹)_ij| (R_j/2^b_j + η + μ).

This induction accounts for propagation through earlier rows. The sum
of the e_i plus the unmeasured tail ε/3 is below 0.869ε. Clock width
sets the available nominal phases. It does not guarantee the much
finer physical repeatability required by the jitter budget.

[Tests](test_observer_ticks.py) check both invisible harmonics on all
8192 coarser ticks and simulate the combined error envelope on the four
previous fixtures. The coefficient error sums in units of ε are 0.5772,
0.0576, 0.4471 and 0.0574 rounded upward to four places (the first is
approximately 0.577100002). This is a rational simulation with a written
error argument. No physical clock was tested. The query count is a
sufficient budget, with no claim that 273 is minimal.

## Choosing the clock origin saves two address bits

Allow one fixed phase origin chosen before observing the signal. For
m ≥ 5 and ε = 4^(−m), the minimum dyadic phase **index** width becomes
m under ideal comparisons. The offset remains fixed across the entire
experiment. A quarter-tick offset still requires the ability to place
the origin at a fraction of a tick. The saving concerns the number of
addressable ticks, with no implied improvement in physical timing.

**Sufficiency.** Use N = 2^m and phases t_k = 2π(k+1/4)/N. The carrier
never vanishes. Divide by it and subtract 2. All terms above m vanish,
the mth sine is constant 1, and the (m−1)st is (−1)^k / √2.
Lower sine columns have distinct nonzero frequency pairs ±2^j modulo
N, disjoint from the constant and alternating columns. Summing roots
of unity therefore gives orthogonal nonzero columns and recovers the
prefix. Its omission error is at most ε/3. The finite inverse has
finite gain, so finite comparison precision suffices for the remaining
2ε/3 slack.

**Necessity for every fixed offset.** On a grid of 2^(m−1) ticks with
origin φ, the phase at frequency 2^(m−1) is always x = 2^(m−1)φ
modulo 2π. Set a = −cos x (2+cos(2x)) and define

    H(y) = a sin y + sin(2y) + sin(4y)/4.

Then H(x) = 0 and |a| ≤ 3. The two signals
2 sin t ± ε sin t H(2^(m−1)t) are admissible since the coefficient
budget at index m−1 is 4ε. They agree at every tick and on all coarser
subgrids. At y = π/6 and π/6−π the first term changes sign while the
last two total 5√3/8. At least one choice has H(y) > 43/40.
At t = π/2 + y/2^(m−1) the carrier is at least 31/32 and the extra
phase at frequency 2^(m−1) is a whole number of turns. The deviation
from baseline thus exceeds ε. [Lean](ObserverOffset.lean) checks the
cancellation, sign choice and off-grid witness. The discrete Fourier
upper bound is a written argument.

**Matched numerical budget.** At m = 12, the [offset decoder](observer_offset.py)
uses 13 selected ticks on the 4096-tick grid and 33 comparisons per
tick. Using the rational inverse check above with a vanishing sampled
tail and the same drift, rounding and jitter allowances as the 14-bit
experiment, the uniform bound is below 0.975ε. The unmeasured tail
still costs ε/3 between ticks. [Tests](test_observer_offset.py) cover
the four earlier fixtures and residue separation for m = 5 through 24.
This decoder spends 429 answers versus 273 for the triangular decoder.
Neither count is a lower bound on queries.

## Which uniform clocks work?

Restore the fixed origin and allow any positive integer N ticks per
turn. For m ≥ 5 the complete criterion for uniform reconstruction to
ε = 4^(−m) with exact phases and sufficiently precise comparisons is

    the 2(m+1) residues ±2^j modulo N, 0 ≤ j ≤ m, are all distinct.

This makes the minimum tick count linear in m. It is at least 2m+3
since zero cannot be used. The smallest power of three at least
3(m+1) works by the [factor-of-three argument](SQUARE_COVER.md#a-second-phase-grid-improves-noise-tolerance),
and is less than 9(m+1). In particular a fixed-origin clock needs only
log₂ m + O(1) address bits if its period need not be a power of two.
The earlier m+2 address bound applies specifically to binary subdivision.
This result counts nominal ticks, without pricing their synchronization.

**Sufficiency.** At t = 2πk/N divide by the carrier and subtract 2.
At a zero of the carrier the underlying sine sum is known to be zero.
The retained sine columns are orthogonal with squared norm N/2 by
summing roots of unity. Project the samples onto those columns. Each
higher harmonic projects to zero or to one signed basis column. Thus
the total absolute coefficient error due to aliasing is at most the
tail mass ε/3. Omitting the tail itself costs another ε/3 between
ticks. The remaining ε/3 slack permits finite bisection because the
nonzero carrier magnitudes on this finite grid have positive minimum.

**Necessity.** Multiply any residue collision by a power of two to
move its largest index to m. If 2^m equals its own negative modulo N,
then N divides 2^(m+1), and the earlier [invisible pair](#exact-dyadic-clock-width)
applies. Otherwise some j < m has 2^j congruent to ±2^m. Choose the
sign making the following perturbation zero at every tick,

    ε sin t [sin(2^m t) ± sin(2^j t)].

The two opposite perturbations of the baseline both fit the coefficient
box. Put u = π/2^(m+1) < 1/16. At t = π/2+u and π/2+3u the high
harmonic is respectively +1 and −1. For j ≥ 1 the lower harmonic has
a common sign at both points, with magnitudes sin z and sin(3z) for
z = 2^j u in [2u,π/4]. Both are at least u by the sine chord bound.
For j = 0 the two magnitudes are cos u and cos(3u), also at least u.
At one candidate the terms reinforce. Even the smaller carrier gives
cos(3u)(1+u) > 1. No one reconstruction can cover both signals.
[Lean](ObserverAlias.lean) verifies the chord, carrier and reinforcement
inequalities. The modular reduction and Fourier argument are on paper.

| m | 5 | 12 | 16 | 32 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum N | 13 | 29 | 37 | 67 | 131 | 263 |

**Matched benchmark.** At m = 12 the 29-tick grid works while 32 ticks
fail. The [decoder](observer_alias.py) uses 14 positive half-turn phases
and 36 answers each. All 14 signed frequency pairs through index 13
are represented, so the omitted tail of mass T ≤ ε/12 folds into those
coordinates. Folding preserves the total absolute mass bound 4/3.
The rational inverse check uses coefficient bounds 4^(−j)+T for the
matrix defect, then charges 2T for aliasing and omission. The resulting
uniform bound is below 0.906ε with the same drift, rounding and jitter
allowances as the 14-bit benchmark. [Tests](test_observer_alias.py)
check grid arithmetic and all four simulated signals. The 504 answers
exceed the 273 needed on the original 16384-tick grid. A finer clock
can simplify the query protocol even when it adds no necessary phases.

## The smallest shifted uniform grid at m = 12

At ε = 4^(−12), allow one selectable origin and an arbitrary positive
integer number N of evenly spaced ticks per turn. The minimum is
**19 ticks**. The offset must stay fixed throughout the experiment.
The lower bound allows unlimited exact readout. The upper bound uses
a particular calibrated offset.

### Excluding smaller periods

On the shifted grid, sine columns with the same frequency up to sign
modulo N lie in the span of the same discrete sine and cosine pair.
The origin changes their linear combination. Residues equal to their
own negatives supply at most one dimension. Group the first twelve
columns, indices 0 through 11, and add the smaller of each group's size
and its span dimension. For N from 1 through 18 the resulting rank caps
are respectively

    1 2 2 3 4 3 6 4 6 5 10 4 12 7 8 5 8 7.

Whenever this cap is below twelve, take a nonzero invisible combination
and scale until one coefficient reaches its box limit. Its magnitude
is at least 4ε. To see why this matters between ticks, expand
sin t sin(2^j t) as half the difference of cosines at 2^j−1 and 2^j+1.
Index zero has an exclusive constant term, index one an exclusive
frequency 1, index two an exclusive frequency 5, and every higher
index an exclusive lower frequency. By orthogonality, the normalized
root mean square of the perturbation is at least 4ε/(2√2) > ε.
The two opposite perturbations therefore cannot share a reconstruction.

### Why thirteen also fails

Indices 0, 6, 12 have residues 1, −1, 1 modulo 13. Their three sine
columns lie in one two-dimensional span for any origin. Write an
invisible combination in units of ε as

    a sin t + b sin(64t) + c sin(4096t).

Scale it to the coefficient box boundary and choose its overall sign
so a ≥ 0. If a or b saturates, its magnitude is at least 4 in these
units. Otherwise |c| = 1. Because the grid sine and cosine columns at
residue 1 are independent, the three associated unit phase vectors
weighted by a,b,c sum to zero. The triangle inequality gives
a+|b| ≥ |c|, hence total absolute mass at least 2 in either case.

At t = π/2 ± π/128 ± π/8192, the two independently chosen signs
align the 64 and 4096 harmonics with their coefficients. The carrier
and both harmonic magnitudes exceed 0.99. Multiplying by the carrier
still leaves a deviation greater than ε. [Lean](ObserverRank.lean)
checks the sign construction and off-grid inequality. The rank and
orthogonality arguments are on paper.

### Nineteen suffices

Use an origin one fortieth of a tick after zero. The [decoder](observer_rank.py)
samples ticks 1 through 18 at turns (40j+1)/760. It retains indices
0 through 17 and uses 36 answers per tick. The general rational
inverse certificate applies with omitted mass T = ε/768 and sampling
margin T + 6u + ε/128 + (16/3)ε/4096 + 2^(−37) + 4/2^36.
The uniform error bound is below 0.921ε. [Tests](test_observer_rank.py)
check the rank table, residues, certificate and four noisy fixtures.

Relative to the fixed-origin 29-tick benchmark, the 19-tick design
uses more comparisons (648 versus 504), the same jitter budget and
half the threshold drift allowance. The minimum concerns grid size
under ideal readout. The two numerical certificates do not establish
a minimum at matched hardware tolerances.

## Nineteen ticks at matched hardware tolerances

The smaller drift allowance above was a limitation of that certificate.
At the same ε = 4^(−12), **19 remains minimal with the 29-tick
benchmark's entire error budget**. The ideal lower bound applies
because zero errors are allowed. For sufficiency, change the origin
to 20/81 of a tick and measure every tick 33 times. The total is 627
answers. Keep the same threshold drift ε/64, phase jitter ε/4096
radians and threshold rounding allowance 2^(−37).

**Design choice.** Frequencies j and j+9 coincide up to sign on the
unshifted grid since 2^9 + 1 = 27·19. The shift separates their
two sampled directions by a sine factor of magnitude
|sin(2π·27·2^j·20/81)| = √3/2. The offset was selected after comparing
candidate gains. Fit 18 columns using all 19 observations. Retain only
the first 14 output coefficients. Columns 14 through 17 therefore
enter the fit without requiring precise reconstruction of their own.
Their omission from the output is charged explicitly.

**Joint error.** Let C be the proposed rational 14 by 19 decoder.
For a residual vector e with |e_j| ≤ R, choose signs s_i agreeing
with the entries of Ce. Then

    Σ_i |(Ce)_i| ≤ R max_s Σ_j |Σ_i s_i C_ij|.

[Lean](ObserverVertex.lean) checks the inequality. Simultaneously
negating all signs leaves the sum unchanged, so the [rational checker](observer_vertex.py)
evaluates 8192 sign choices by Gray code. The maximum is about 29.7264
versus 54.7076 from adding absolute matrix entries individually. For
the earlier 18-output inverse at the original offset the joint gain
was about 67.78, still too large for that bound to certify matched drift.

For the new design, let A contain all 18 fitted columns. The checker
bounds error by the joint gain times

    R = ε/64 + (16/3)ε/4096 + 4/2^33 + 2^(−37) + 6u + ε/768,

plus Σ |(CA−[I₁₄ 0])_ij| 4^(−j) and the output tail ε/12.
The two tail terms have different roles. Harmonics from index 18
onward can perturb every measurement, and from index 14 onward are
absent from the reconstruction. The resulting bound is below 0.862ε.
[Tests](test_observer_vertex.py) independently compare the dual search
with exhaustive input signs on small rectangular matrices and check
the four previous fixtures. This is a worst-case model certificate
and a simulation, with no physical calibration test.

## Minimum shifted period at every precision

Let m ≥ 5 and ε = 4^(−m). The origin may be chosen once before
sampling. Use ideal timing and arbitrarily precise finite comparisons.
For each non-dyadic N write N = 2^v n with n odd and greater than 1.
Let h be the first positive exponent with 2^h ≡ s modulo n for
s = 1 or −1. Then the minimum tick count is

    min { N non-dyadic : v + 2h > m }.

For odd N this inequality characterizes successful periods exactly.
For the minimum over all N the proof bypasses some large even periods,
without needing to classify them. This concerns nominal address count.
The finite-precision certificates above remain specific to m = 12.

### Why the count works

At tick k use phase 2π(k/N+α). Signed frequency classes are the
residues of 2^j up to sign. The first v classes are singletons, since
their powers of two have distinct divisibility below 2^v. Starting
at j = v there are h classes repeating in order. Each class uses two
orthogonal discrete directions, sine and cosine, since n > 1 excludes
zero and the Nyquist residue. Thus the first v+2h columns include
one representative per transient class and two per repeating class.

Set D = 2^h−s, let g be the largest power of three dividing D/n,
and choose α = 1/(3gN) turns. The carrier never vanishes, since 2Nα
is not integral. Divide by the carrier and subtract 2. In a repeating
class align the sign of the frequency at j+h with that at j. Up to
an overall sign, their phase directions differ by

    (s·2^(j+h)−2^j) α = s·2^(j−v) (D/n)/(3g) turns.

This is ±1/3 modulo one, so the absolute inner product of the unit
directions is 1/2. Repeated directions cycle through a subset of three
orientations up to sign. In particular j+6h has the same direction as j.
To see this, put q = s·2^h. The six successive increments in turns
are the displayed increment times 1,q,…,q^5. Their sum is integral
because q is ±1 modulo three. This also gives a short description of
the offset. Since 3 divides D only when it divides 4^h−1, the earlier
factor-of-three identity gives g ≤ 3h, hence denominator at most 9hN.

### Why the infinite tail leaves room for finite precision

Take the columns through index m. Project each sampled frequency class
onto its retained direction when there is only one, solve in the
two-direction basis when there are two, and ignore empty classes.
A unit tail direction contributes absolute coefficient mass at most 1
in a singleton class and at most 2 in a paired class. In the latter
case its coordinates satisfy a²+b²±ab = 1. The total tail mass T is
at most ε/3. One must still get strict slack for threshold quantization.

If m < v, the omitted terms never project onto the transient prefix.
Otherwise index v+6h exceeds m and folds exactly onto index v.
Its coefficient budget w = 4^(−(v+6h)) is positive. Summing the
individual coefficient budgets, the folded contribution is at most
2ε/3−w, even if that coefficient happens to be zero. Adding the
omitted waveform costs at most ε/3. Finite-dimensional inversion
has finite gain and can use half the remaining slack. This conservative
slack may require extremely precise readings.

### Lower bound and the borderline triple

If v+2h < m, the first m columns are dependent for every offset.
The exclusive-frequency argument in the 19-tick example applies
unchanged. A saturated coefficient has magnitude at least 4ε.

If v+2h = m and h ≥ 3, use the three indices v,v+h,v+2h in one
class. Normalize an invisible combination to the box boundary in
units of ε. Its absolute coefficient sum is at least 2. Either an
earlier coefficient saturates, or the last has magnitude 1 and the
other two must balance its unit direction.

To align the terms between ticks, start at π/2. If v = 0, reverse
the entire combination if needed so its first coefficient is positive
or zero. Otherwise move by at most π/2^(v+1) to the nearest desired
signed peak of the first harmonic. This is possible because the
starting argument is a multiple of π. Successively move by at most
π/2^(j+1) to the desired peak for each later index j. Each preceding
peak position is a multiple of π at the next frequency. In any
earlier harmonic's own argument the subsequent changes total at most
(π/2)(1/8+1/64) < 0.23, so each aligned magnitude exceeds 0.95.
The carrier displacement is at most (π/4)(1+1/8+1/64) < 0.90 for
v ≥ 1, and smaller for v = 0. Hence the carrier exceeds 0.55.
The deviation exceeds ε since 0.55·0.95·2 > 1.

### Why the remaining exceptions cannot minimize

A power of three N at least 3(m+1)/2 has h = N/3 by the earlier
divisibility calculation. Taking the least such power gives a working
period below 9(m+1)/2. Powers of two require at least 2^m ticks by
the shifted dyadic result. At equality v+2h=m with h = 1 or 2, the
odd part n must be 3 or 5 respectively, so N ≥ 5·2^(m−4).
For m ≥ 7 both exceptional bounds exceed 9(m+1)/2 by induction.
At m = 5,6 the working periods 7,11 respectively beat both bounds.
This completes the minimum argument.

| m | 5 | 6 | 12 | 16 | 32 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum shifted N | 7 | 11 | 19 | 19 | 37 | 67 | 131 |

[Lean](ObserverPeriod.lean) checks the mixture, slack, cancellation
mass and reinforcement inequalities. The period arithmetic, geometry,
and minimum proof are on paper. [Tests](test_observer_period.py)
compare the [selector](observer_period.py) with direct frequency
grouping through 400 ticks and check minima through m = 200.

## Exact return and a uniform stability margin

For the minimum shifted periods above one can do better than an
exponentially small leftover margin. Use h ≥ 3, D = 2^h−s,
B = 2^h+s, q = D/n, β = round(B/3)/B. Choose k nearest q/4−β.
The [returning origin](observer_period.py) is (k+β)/(qN) turns.

Since DB = 4^h−1, every grid phase multiplied by 2^v(4^h−1) is
an integer number of turns. Every harmonic from index v therefore
repeats exactly after 2h indices. Fit the full v+2h columns. Folding
all later coefficients onto these columns costs at most the tail
mass T in coefficient error and T again between samples, with
T ≤ ε/3. No arbitrary two-direction mixture is needed.

The separation of paired directions in turns is ±2^j β for
0 ≤ j < h. For j ≤ h−2 it differs from ±2^j/3 by at most
2^(h−2)/(3B) ≤ 2/21. Its distance to the nearest half-integer is
at least 1/14. For j = h−1 double the phase and use 2^h β ≡ −sβ
modulo one and β ∈ [2/7, 8/21]. Thus the absolute sine of each
separation is at least 2/7 by the sine chord bound. The two-column
Gram matrix on unit directions has minimum eigenvalue at least 2/49.

The fractional tick offset w = (k+β)/q lies in [1/12,5/12] since
q is odd and either q = 1 or q ≥ 3. For carrier division, double
all phase turns and take distances to integers. The resulting grid
has P = N/gcd(N,2) distinct points with multiplicity N/P. Its shift
in grid units is 2w/gcd(N,2), at least 1/12 from an integer. The
nearest distance is at least 1/(12P) and the jth nearest for j ≥ 2
is at least (j−1)/(2P) by spacing. The sine chord bound and
Σ_{k≥1} k^(−2) ≤ 2 give a sum of squared reciprocal carrier values
at most (N/P)(36+2)P² ≤ 38N².

If each amplitude estimate has error at most η, orthogonal least
squares after carrier division gives squared coefficient error at
most 49·38Nη², using squared column norm N/2. There are at most N
columns. Cauchy–Schwarz bounds total absolute error by 44Nη. Thus
η ≤ ε/(132N) suffices with both tail charges. The minimum selector
has h ≥ 3 since h = 1,2 require at least the large exceptional
periods excluded above. [Lean](ObserverReturn.lean) checks the Gram,
separation and error-budget inequalities. The grid argument is on paper.

**19 ticks.** With the same origin 3236/262143 turns the [decoder](observer_return.py)
uses 18 fitted coefficients. The rational joint-gain certificate gives

| m | Answers | Threshold drift | Uniform error bound |
|---|---:|---:|---:|
| 16 | 836 | ε/64 | 0.993ε |
| 17 | 874 | ε/256 | 0.956ε |

Both allow ε/4096 radians of jitter, ε/8192 rounding and ε/1024
bisection radius. [Tests](test_observer_return.py) check offsets
through 400 ticks and simulate both precisions on four inputs. These
are sufficient error allowances. The drift limits need not be sharp.

## What survives a finite archive

[One archive value, arbitrarily many nearby answers](FINITE_ARCHIVE.md)
connects the clock model to 42's future-task result. Even restricting
each signal to finitely many active harmonics, one finite record value
admits arbitrary later binary blocks near a single reference waveform.
The precision needed to distinguish the alternatives grows with depth.
