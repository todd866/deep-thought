# How much can an entire oscillator record hide?

[BalancedPendulum.lean](BalancedPendulum.lean) lifts one scalar trajectory
to a connected population. The observer sees every labelled node's
(cos θ, −sin θ θ′) at every instant. Each node feels gravity −sin θ
and every other node through K sin(θⱼ − θᵢ), with K > 0.

## Building a family

Make n blocks. In each put two pendulums at a and two at −a, with
velocities v and −v respectively. The first two are twins and the
last two are twins. Choose independently which twin pair gets +a.
Give each of the 2n twin links a distinct positive extra weight Wᵢ.

Each twin link contributes zero along these motions. The 2n opposite
pendulums supply a nonzero torque whenever sin(2a) ≠ 0. The equation is

    a′ = v,    v′ = −sin a − 2n K sin(2a).

For every solution of this equation, weighted_trajectory proves the
network equations and equality of the observations at every time.
The proof assumes the scalar solution. The distinct theorem separates
the underlying signs when sin a ≠ 0. The elementary count is 2ⁿ choices
and 2ⁿ⁻¹ after identifying global reflection for n ≥ 1. Each twin pair
is identifiable by weighted degree (4n−1)K + Wᵢ. Weight-preserving
permutations can only swap identical twins. This degree argument and
count are analytic consequences outside the Lean declarations.

## What makes the ambiguity physical?

Increase a single link from a reference twin to one member of a different
block by δ. The initial change in the reference cosine's second derivative
is zero for equal signs and δ sin a sin(2a) for opposite signs. The same
perturbation applied simultaneously from the reference to one node of
each other block reveals each relative sign at the corresponding target,
provided δ sin a sin(2a) ≠ 0. This uses ideal curvature measurements.
The [tests](test_balanced_pendulum.py) sum all edges for 62 assignments
and check a single probe. The probe formula is a paper deduction.

The invisible choices are discrete initial conditions on a special
invariant family. They share one scalar motion. This gives unbounded
hidden configurations with a fixed observed waveform at K = κ/(2n),
without increasing the number of independent evolving phases. Generic
perturbations, attraction to this family and irreversible memory are open.

## Distinct block motions and a closed observation law

[CollectiveReadout.lean](CollectiveReadout.lean) removes the requirement
that the blocks follow the same motion. Let each block i have angle aᵢ
and velocity vᵢ with its twins arranged as before. The common gain is
C = 1 + 4K ∑ⱼ cos aⱼ. Each pair of opposite angles contributes a
sine difference sum of −2 sin aᵢ cos aⱼ. Duplicating the pair gives
the factor four. The reduced equations are aᵢ′ = vᵢ and
vᵢ′ = −C sin aᵢ.

Every supplied solution lifts to the weighted network for every choice
of block signs. At a time when all sines are nonzero the signs give
distinct configurations. Different blocks can have different initial
angles and speeds. Their dynamics remain coupled through C. The result
does not require rational independence or imply it.

Write x = cos a, y = x′ and z = v² in each block. Lean verifies

    x′ = y
    y′ = C(1−x²) − xz
    z′ = 2Cy.

These equations are polynomial in the retained variables. At a = 0
the instantaneous pair (x,y) = (1,0) hides every speed, so a prediction
of y′ from that pair alone can fail. With the gain known from all the
cosine readings, the curvature w = y′ gives

    z = y² + x[C(1−x²) − w].

This identity avoids division even at x = ±1. It uses ideal second
derivatives. The sign ambiguity survives even that measurement. The
usual uniqueness theorem for smooth ODEs then gives identical future
cosine histories from equal (x,y,z) on their common existence interval.
This uniqueness consequence is analytic. The [test](test_collective_readout.py)
checks full weighted forces and recovery across 32 sign choices, including
zero sine and near-zero cosine. No attraction or stability claim follows.

## Can the twin condition form in finite time?

[TwinGap.lean](TwinGap.lean) considers two nodes with identical forcing
laws evaluated at their own angles. Put h = 2 sin((a−b)/2), v = a′−b′
and D = r²h² + v². The chord removes the coordinate seam at 2π.
For a common drive ∑ⱼ wⱼ sin(qⱼ(t)−a), choose r > 0 with
r² ≥ ∑ⱼ |wⱼ|. The source angles may depend on the network itself.

For twins in the weighted system use a source at zero with weight one,
all N nodes with weight K, and the two twin angles again with weight W
each. Self terms vanish. This gives r² = 1 + N|K| + 2|W|.
The sine difference bound gives |v′| ≤ r²|h|, while |h′| ≤ |v|.
Lean proves exp(2rt)D(t) is nondecreasing for the supplied trajectories.
Thus a pair with D(0) > 0 cannot become exact twins at finite t ≥ 0.
Reaching D(t) ≤ E for 0 < E < D(0) requires

    t ≥ log(D(0)/E)/(2r).

This is a lower bound on time to physical proximity. It gives no waiting
time for equal projected records and no guarantee that proximity occurs.
With K scaled as 1/N and bounded W, r can be fixed as N grows.

For unit gravity alone, take b = π and a = π − 4 atan(exp(−t)).
Direct differentiation gives a″ = −sin a and D = 32 exp(−2t)/(1+exp(−2t))²
for r = 1. This analytic example attains the decay exponent asymptotically.
It rules out a smaller universal exponent in that limit and says nothing
about typical attraction. [Tests](test_twin_gap.py) check this trajectory
and the coupled force inequality. Exact finite-time entry from split
twins is excluded. Formation of approximate balance remains open.

## Formation of approximate agreement for a prescribed finite interval

[TwinWindow.lean](TwinWindow.lean) specialises to two undamped pendulums
with reciprocal coupling 1/2 and unit gravity. Define the squared gap
D = 4 sin²((a−b)/2) + (a′−b′)². Here the chord has weight one, unlike
the weighted bound above. The exact solution a = 2 atan t, b = −a has

    D(t) = 16/(1+t²).

It starts at equal angles with opposite speeds ±2. Both approach the
inverted position from opposite sides. The coupling is active along the
orbit. At this particular strength the opposing torques cancel to first
order near the inverted state, giving algebraic approach.

Fix 0 < E ≤ 4 and 0 ≤ T ≤ H with 64/(1+T²) ≤ E. For any supplied
solution whose initial squared Euclidean error from (0,0,2,−2) in
lifted angles and velocities is at most E exp(−3H)/8, Lean proves

    D(0) > E,    D(t) ≤ E for all T ≤ t ≤ H.

The tracking proof bounds error growth by exp(3t). The initial states
can vary in all four coordinates. This is a sufficient radius for each
finite horizon. It shrinks with H, so the theorem gives no fixed open
basin of permanent attraction. The solution structure assumes motions
defined for all real times. Only the reference is constructed in Lean.
The [independent integration test](test_twin_window.py) checks the orbit
and two asymmetric perturbations. This models physical proximity.
Writing a durable record would require a separate interaction.

## Arbitrarily late separation with matching local records

[TwinEscape.lean](TwinEscape.lean) lifts a supplied scalar run with
a(0) = 0, a′(0) = 2 + ε, ε > 0, and a″ = −sin a (1+cos a) to the
coupled equations with b = −a. Put δ = 4ε + ε². Lean proves

    a′² = δ + (1+cos a)²,      D = 8(1+cos a) + 4δ.

The positive speed is at least √δ. After every deadline there is a full
turn with D = 16 + 4δ. At that instant the angles coincide modulo 2π
and the velocities point in opposite directions. The cosine and its
time derivative agree between the nodes for the entire run, even then.

For the preceding window choose 0 < ε with 2ε² ≤ E exp(−3H)/8.
The theorem temporary proves the same motion starts outside tolerance,
stays inside throughout [T,H], and exceeds 16 arbitrarily late.
The [global launch proof](TwinLaunch.lean) now constructs such runs
for every initial speed above two. Consequently no open neighbourhood of the reference launch
consists entirely of permanently converging pairs. Other basins and
typical behaviour are separate questions. Within this family a sufficiently
accurate absolute record can distinguish launches through curvature.
Equality here compares the two nodes of one run.

### How long does the first turn take?

The following bounds are analytic. By symmetry about π, integrate the
reciprocal speed over half a turn and double. Set x = tan((π−a)/2)
on that half and x = δ^(1/4)y. The full turn time τ satisfies

    δ^(1/4) τ = 4 ∫₀^∞ dy / √((1+√δ y²)² + 4y⁴).

For 0 < δ ≤ 1 the denominator lies between (1+2y²)/√2 and 1+3y²
by the Euclidean norm inequalities. Integrating yields

    2π/√3 ≤ δ^(1/4) τ ≤ 2π.

The [quadrature tests](test_twin_escape.py) compare direct integration
in a with the transformed integral. For excess speeds 10⁻⁵, 10⁻⁹ and
10⁻¹³ the first turns take about 65.89, 659.41 and 6594.13 model time
units. These are full turns, not first exits from a tolerance band.

### Even a continuous full-state record can be ambiguous

[TwinLaunch.lean](TwinLaunch.lean) supplies the missing global trajectory.
For u > 2 put V(x) = √(u²−4+(1+cos x)²). Integrate 1/V from 0 to x.
The resulting travel time has derivative at least 1/u and takes every
real value. Its inverse has derivative V, and differentiating again
recovers the acceleration. This supplies the Run used in TwinEscape
without an existence premise.

[TwinHorizon.lean](TwinHorizon.lean) fixes the reference record to the
actual angles and velocities of the critical launch, continuously on
[0,H]. Admit squared Euclidean error at most B at every instant, using
real lifts of both angles. For any finite H ≥ 0 and B > 0 choose

    ε = √(B / (2 exp(3H))).

The fast launch with speeds ±(2+ε) has initial squared error 2ε².
The tracking inequality keeps the error within B throughout [0,H].
Yet this launch has squared physical gap above 16 arbitrarily late,
while the reference gap tends to zero. No single yes/no verdict on
this record classifies every compatible motion correctly.

The two motions differ at launch. Exactly measured initial velocities
distinguish them. The alternative depends on H and B. This is a
worst-case obstruction for the stated noise model, with no probability
claim or lower bound on typical prediction error. The [numerical
check](test_twin_window.py) follows an explicit witness to a later return.

### Sharp power of the observation horizon for the fast family

[TwinPolynomial.lean](TwinPolynomial.lean) compares each fast launch to
the same critical record on [0,H]. Use lifted real angles and velocities,
with B the maximum allowed squared error of the four coordinates combined
at each time. Fix 0 < B ≤ π². As H grows the supremum of compatible
excess parameters δ is of order H⁻⁴. The constants are not sharp.

* Sufficient. Every 0 < δ ≤ (1+H)⁻⁴ has a global escaping solution with
  squared error at most 10δ(1+H)² throughout. At the upper endpoint this
  is ≤ B once (1+H)² ≥ 10/B. The proof uses the decreasing cosine on
  the climb. For the phase difference d, the derivative of d²/(1+t)
  is at most δ until the fast angle reaches π. The remaining angular
  distance of the reference to π is at least 2/(1+t), ruling out that
  crossing on the specified window.
* Necessary. Every compatible fast solution satisfies
  δ H⁴ < [π(1+π²/2)]⁴ for H > 0. For r = δ^(1/4) the bounded coordinate
  arctan((a−π)/r) advances at rate at least r/(1+π²/2) while 0 ≤ a ≤ 2π.
  The error bound keeps the fast angle in this range. The mean value
  theorem then bounds H.

The earlier exponential estimate still covers perturbations in all four
initial coordinates. These matching powers concern the one-parameter
antisymmetric faster launches only. A tenfold increase in observation
duration reduces the asymptotic scale of compatible δ by four orders
of magnitude. No statistical model of measurement noise is assumed.

### Leading constant and the effect of precision

Let D(H,B) be the supremum of compatible positive δ for the fast family.
Put r = δ^(1/4) and let τ be the first full turn. The following asymptotic
is a paper derivation using the uniform estimates in [TwinTurn.lean](TwinTurn.lean).
For each **fixed** 0 < B ≤ π², as H tends to infinity,

    C D(H,B)^(−1/4) = H + s_B + O_B(1/H),
    C = 4 ∫₀^∞ (1+4y⁴)^(−1/2) dy = Γ(1/4)² / √(2π),
    2[(π−2 atan s_B)² + 4/(1+s_B²)²] = B.

In particular H⁴ D(H,B) tends to C⁴ ≈ 756.29088. Changing the precision
moves the boundary by a finite time offset. The estimates are not uniform
as B tends to zero.

**Travel time.** In the earlier integral for rτ, set y = tan u. The
integrand including the factor four becomes
4/√((cos²u + r² sin²u)² + 4 sin⁴u). Its derivative with respect to r²
is bounded on the compact rectangle 0 ≤ u ≤ π/2, 0 ≤ r² ≤ 1, since
the denominator never vanishes. Hence τ = C/r + O(r). Substitution
z = 4y⁴ evaluates C by the beta integral.

**Uniform comparison.** Lean proves a full turn exists, that at half
time the angle is π, and that the two halves are exact time reflections.
It bounds the squared error of one node against the critical solution
on the incoming half by 5δ(1+τ)² = O(r²). At time τ−s on the outgoing
half, the same bound holds against (2π−2 atan s, 2/(1+s²)).
Meanwhile the actual reference at τ−s differs from (π,0) by O(r)
uniformly for 0 ≤ s ≤ τ/2, since τ−s ≥ τ/2. Both nodes contribute
equally. Thus the squared record error is O(r²) on the incoming half
and F(s)+O(r) uniformly on the outgoing half, where F is the left side
of the equation for s_B.

**Taking a supremum.** F decreases strictly from 2π²+8 to zero and has
negative derivative at s_B. For some fixed M depending on B and all
small r, the entire record fits through τ−s_B−Mr, and fails by τ−s_B+Mr.
This brackets the first loss of compatibility without assuming the actual
error is monotone. Replacing τ by C/r and enlarging M preserves both
bounds. Necessity from TwinPolynomial gives r = O(1/H) for every fit.
Consequently C/r ≥ H+s_B−O_B(1/H) for all fits. Conversely taking
r = C/(H+s_B+A/H) for A sufficiently large guarantees a fit since
A/H ≥ Mr. These bounds pass to the supremum without requiring that it
be attained or that the compatible set be an interval.

The [numerical check](test_twin_escape.py) computes the outgoing crossing
by angle quadrature. Predicted offsets s_B for B = 0.5, 2 and 8 are
approximately 4.031, 2.020 and 0.905 model time units respectively.
This calculation concerns continuous lifted-angle and velocity readings.
Sampling, wrapping and different noise models require separate analysis.

### How much tuning does the fourth power require?

For angles a and −a with coupling K per edge the scalar equation is
a″ = −sin a − K sin(2a). Set μ = 1−2K and δ = a′(0)²−4 with a(0)=0.
[TwinDetune.lean](TwinDetune.lean) proves

    a′² = δ + (1+cos a)² + μ sin²a.

At zero excess with μ = r² > 0, Lean constructs the trajectory
a(t) = 2 atan(sinh(rt)/r) starting at speed 2. The distance to π
decays as 4r exp(−rt). At μ = 0 the reference is 2 atan t,
with distance asymptotic to 2/t. This change in the order of the
zero of the squared speed is what changes the time scale.

For μ < 0 the minimum of the right side occurs at cos a = −1/(2K).
Lean proves that reaching π requires δ ≥ μ²/(1−μ). Equality is a
stationary barrier: the angle at the minimum with zero speed is an
equilibrium, so uniqueness excludes finite arrival from the launch.
Above threshold the positive launch completes a turn because speed
is bounded below. These strict conclusions use ordinary ODE arguments.

**Travel time away from criticality.** The following steps are analytic.
For a positive rotation, substituting x = tan((π−a)/2) on the incoming
half and doubling gives

    τ = 4 ∫₀^∞ dx / √[δ(1+x²)² + 4x⁴ + 4μx²].

For fixed μ > 0 this is log(1/δ)/√μ + O_μ(1) as δ decreases to zero.
Indeed the parts below √δ and above 1 are bounded by 4 and 2.
Between them replace the integrand by 2/(√μ x). The absolute error
is bounded by a constant depending on μ times δ/x³ + x, whose integral
is bounded. The time for a single rotation grows logarithmically here.

**Crossover.** Let μ/√δ tend to a fixed m > −1. Substituting x = δ^(1/4)y
gives the denominator scaling checked in Lean. In the limit

    δ^(1/4) τ → 4 ∫₀^∞ dy / √(1+4y⁴+4my²).

For m bounded away from −1 the denominator squared is at least a
positive multiple of 1+4y⁴, by 4y² ≤ 1+4y⁴. Dominated convergence
applies. At m = −1 the limiting integral diverges and for m < −1 the
barrier prevents the turn for sufficiently small δ. Thus coupling
errors of order √δ can affect the leading constant. In the critical
scaling δ of order H⁻⁴ this corresponds to detuning of order H⁻².
These are turn-time statements. A matching theorem about the full
record at other couplings would need its own error comparison.

[Tests](test_twin_detune.py) check the orbit and barrier, the logarithmic
slope and the crossover integral with independent log-coordinate quadrature.

### What a population can change

For n blocks and 4n pendulums, set the common edge weight to K = 1/(4n).
The extra twin weights still exert zero torque on this family. For equal
angles the effective two-node coupling is 2nK, so criticality requires
4nK = 1. A fixed edge strength can hit this at most once as n varies.
A fixed normalized budget 4nK preserves its chosen regime. Neither law
by itself adapts a mistuned budget.

[PopulationGain.lean](PopulationGain.lean) permits different block
motions. Write C = 1 + mean cos aᵢ, vᵢ = aᵢ′ and vᵢ′ = −C sin aᵢ.
The conserved quantity is mean vᵢ² − C². On its zero level Lean proves

    C³(2−C) − C′²
      = C² Var(cos aᵢ)
        + (1/(2n²)) ∑ᵢⱼ (vⱼ sin aᵢ − vᵢ sin aⱼ)².

Variance uses divisor n. Both terms are nonnegative. At 0 < C < 2
equality requires identical cosine readings and a velocity vector parallel
to the sine vector. At C = 2 the instantaneous identity cannot discriminate
between velocity patterns. The [tests](test_population_gain.py) isolate
each contribution, check this endpoint and vary the reflection signs.

**Sharp time bound.** [PopulationWindow.lean](PopulationWindow.lean) proves the following comparison. Start all angles at zero and
take mean squared speed four. Then C(0) = 2 and

    C(t) ≥ 2/(1+t²)    for t ≥ 0.

To see this without dividing by zero, fix ε > 0 and set
u = √((2+ε−C)/(C+ε)). The derivative bound gives
|u′| ≤ (1+ε) C^(3/2) √(2−C) / ((C+ε)^(3/2) √(2+ε−C)) ≤ 1+ε.
Therefore u(t) ≤ √(ε/(2+ε)) + (1+ε)t. Square, multiply by C+ε and
let ε decrease to zero. Lean proves the upper derivative estimate needed
for this argument. The comparison also works from any s ≤ t with C(s) > 0.
Writing u₀ = √((2−C)/C), it gives u₀(t) ≤ u₀(s) + t−s and ensures C(t) > 0.
Thus the delay t−u₀(t) cannot decrease. In particular, once C(s) is strictly
above the envelope at s ≥ 0, the inequality stays strict at every later
finite time (the Lean theorem `no_catch_up`). The gap in C itself can shrink.

**One exact reading determines a history.** [PopulationRigidity.lean](PopulationRigidity.lean)
proves that equality at any T > 0 forces every block to have
cos aᵢ(t) = 2/(1+t²) − 1 throughout [0,T]. A strict gap anywhere earlier
would persist to T. Differentiating the resulting equality for C on the
interval saturates the speed inequality, so the cosine variance vanishes.
Differentiating each cosine twice at the left endpoint gives −vᵢ(0)² = −4.
Thus unequal speed magnitudes force strict delay at every positive time.
This uses C(0) = 2 and critical energy. No approximation enters the proof.

**Size of the gap.** The following local expansion is a paper argument
for zero initial angles. Let wᵢ be the initial velocities, with mean wᵢ² = 4. Smoothness
follows by differentiating the smooth equations repeatedly. At zero,
aᵢ″ = 0 and aᵢ‴ = −2wᵢ, hence aᵢ = wᵢt − wᵢt³/3 + O(t⁴). Expanding cosine,

    C(t) = 2 − 2t² + (4/3 + mean(wᵢ⁴)/24)t⁴ + O(t⁵),
    C(t) − 2/(1+t²) = Var(wᵢ²)t⁴/24 + O(t⁵).

The fourth power matters for observation. Even with fixed, unequal speed
magnitudes, an early enough reading lies within any positive absolute
tolerance of the extremal curve. The exact theorem gives no quantitative
inverse estimate for a noisy measurement at a fixed later time. The numerical test integrates the equations without energy
correction and checks delay at sampled times for three launch patterns.

Every choice aᵢ(t) = ±2 atan t attains the envelope throughout.
Thus collective geometry constrains the fastest possible fall in C
while leaving the orientation signs unresolved. C measures approach to
the inverted configuration. It does not measure arbitrary synchrony,
and the construction supplies no rule selecting the critical energy.

### What one noisy reading can certify

Keep the critical energy and C(0) = 2. Let V be the population variance
of the cosine readings, U = y+ε where |C(T)−y| ≤ ε, and T > 0.
[PopulationBudget.lean](PopulationBudget.lean) bounds the total past spread,

    ∫₀ᵀ V(t) dt ≤ min(4T, 1/T) (1+T²−2/U).

For example, at T = 1 a reading 1.000 ± 0.001 implies a time-averaged
variance at most 2/1001. This controls disagreement between cosine readings
averaged over time and blocks. It leaves individual signs unobserved and
allows brief excursions. A loose error bar may give a bound above the
trivial V ≤ 1. The model parameters and launch conditions are assumed exact.

Write D = 1+t²−2/C. The envelope gives D ≥ 0. Completing a square in the
speed inequality gives tD′−D ≥ V/C², hence (4tD)′ ≥ V. For the second
bound, put w = C(2−C) ≤ 1. Then C′² ≤ C²w(1−V). Expanding (tC′+w)² gives

    C²w (tD′−D−t²V) ≥ 0.

At w = 0 the positive C must equal 2 and V = C′ = 0, so the same
conclusion tD′−D ≥ t²V follows directly. Thus (D/t)′ ≥ V away from zero.
At t = 1/2 the two primitives agree. Switching there avoids any singular
quotient at launch. Both upper bounds increase with the terminal C.

### How large could a brief excursion be?

[PopulationPeak.lean](PopulationPeak.lean) uses the same assumptions.
If B is the upper bound on the integral above, then at every x in [0,T],

    V(x)^(3/2) ≤ 6 ∫₀ᵀ V(t) dt ≤ 6B.

For the reading 1.000 ± 0.001 at T = 1 this gives V(x) ≤ (12/1001)^(2/3)
≈ 0.05238 everywhere, including between observations. This bound applies
to the population variance. A single outlier can have little effect on it.

To see why the bound holds, let δᵢ be the centered cosine and r = √V.
The mean of δᵢ vanishes. In rV′ the derivative of the mean therefore
drops out. Each remaining term −2rδᵢ sin(aᵢ)vᵢ is at most
2δᵢ² + r²vᵢ²/2. Averaging and using mean vᵢ² = C² ≤ 4 gives rV′ ≤ 4V.
The derivative of V^(3/2) is at most 6V even at V = 0. Integrate from
the common launch. No constant here depends on the population size.

### A reachable stress test and the exponent

[SparseLaunch.lean](SparseLaunch.lean) constructs a global solution by
inverting the integral of reciprocal speed. Its theorems `sharp` and
`integral_sharp` rule out every exponent α > 2/3 for any fixed positive
prefactor K. For n = m² with integer m > 4, the active speed is between
m and 2m, so the π/2 crossing occurs at 0 < T ≤ 2/m < 1/2.
At this crossing the active block alone gives V ≥ 1/(4m²). Meanwhile
B ≤ 4T³ ≤ 32/m³. Taking m large enough makes K B^α < V. Since the
true integral lies between zero and B, replacing B with that integral
cannot restore the failed inequality.

**Analytic refinements outside Lean.** Let one of n blocks move, ε = 1/n,
and leave all others at angle and velocity zero. Start the active block
at zero with speed 2/√ε. Its scalar law

    a′ = (2−ε+ε cos a)/√ε = C/√ε

has a smooth positive bounded right side for n ≥ 2. Differentiation gives
a″ = −C sin a and mean v² = C² exactly. At its first crossing of π/2,
V = ε(1−ε) and V′/√V = 2(2−ε)√(1−ε) → 4. The instantaneous constant
is therefore sharp even for reachable states.

Integration with u = tan(a/2) gives the crossing time

    T = √(ε/(1−ε)) atan √(1−ε) ∼ (π/4)√ε.

At this reading U = C(T) = 2−ε. Hence D(T)/ε → π²/16−1/2 > 0 and
B = 4T D(T) is asymptotic to π(π²/16−1/2) ε^(3/2). As V(T) ∼ ε,
no uniform inequality V ≤ K B^α with fixed K and α > 2/3 can hold over
all population sizes and observation windows, even with zero error.
The same obstruction holds for the true integral since it is at most B.
This leaves the optimal prefactor and the fixed-window question open.

At the fixed observation time 1 the same family has C(1) ≥ 2−2/n,
so the exact observation bound B = 2−2/C(1) ≥ 1−1/(n−1) tends to 1.
The peak variance is at most 4/n. Thus this particular construction loses
its force for the observation bound when the horizon is held fixed.

### Follow-up on fixed horizons

The [fixed-window argument](FIXED_WINDOW.md) derives a linear comparison
at each fixed T > 0 and gives a different, nearly fully mobile family
to test optimality. [PhaseMotion.lean](PhaseMotion.lean) verifies the upper comparison. [StationaryMinority.lean](StationaryMinority.lean) verifies optimality at
each fixed positive duration.
Its prefactor depends on the duration. This dependence is essential
for consistency with the verified uniform exponent above.
