# A joint correlation can hide and return under one autonomous law

Start after the [pair write](PAIR_TRANSFER.md), with angles in radians,
n a positive integer, 0 < a < 1 and S = ±1. Relative to uniform
volume the initial density is 1 + S a cos(n(x+y)). The remaining
m = d−2 ≥ 1 angles z_j are independent uniform. Define

    h(z) = 2 arctan(√3 sin z),
    z_j′ = 1,     y′ = 0,     x′ = Σ_j h′(z_j)/(2n).

These are smooth autonomous pairwise interactions with no switching.
Each control phase may start anywhere. Only its angular advance matters.
The vector field is divergence-free and even under simultaneous angle
negation, which gives time reversal. The exact solution is

    x(t) = x(0) + Σ_j [h(z_j(0)+t)−h(z_j(0))]/(2n).

At π the shift is Σ_j h(z_j(π))/n by half-turn antisymmetry. The hidden
state of Pair transfer is reached. Every proper instantaneous marginal
is independent uniform under either sign. At 2π all states return
pointwise on the torus. The initial pair statistic comes back without
an external inverse command. Throughout this motion the full law has
constant relative entropy to uniform by volume preservation.

This is autonomous transfer and readback of a prepared correlation.
Uniform initial data would stay uniform. The construction presupposes
a common angular rate and elapsed time. It neither explains the write
nor derives a physical clock. At the hidden instant the information
is present in the joint configuration even though no fixed proper subset
can infer S from that snapshot.

## Timing sensitivity depends on what is observed

Let U(z) = exp(i h(z)/2) and C(t) be the uniform mean of
U(z) conjugate(U(z−t)). It is real because shifting z by π conjugates
the integrand. It is even by translation. Each omitted control multiplies
the density contrast by C(t), by integrating out that coordinate in
the translated density. Omitting x or y removes the contrast entirely.
The pair moment is S(a/2) C(t)^m. More generally a subset retaining
x,y but missing r controls has optimal sign prediction probability
1/2 + (a/π)|C(t)|^r for equal priors.

C(0) = 1 and C(π) = 0 by the vanishing mean of exp(ih). Both points
have zero derivative by evenness and periodicity. Integration by parts
and Cauchy–Schwarz give

    |C″(t)| ≤ mean |U′|² = mean 3 cos² z/(1+3 sin² z)² = 3/4.

At π the second derivative is the mean of |U′|² cos h, equal to 15/32.
For the two integrals, substituting u = tan z on a centred half-period
yields respectively (3/π) times the integrals over the real line of
1/(1+4u²)² and (1−2u²)/(1+4u²)³. Setting 2u = tan v reduces these to
ordinary cosine powers. Thus

    C(π+e) = 15 e²/64 + O(e⁴),
    C(2π+e) = 1 − 3 e²/8 + O(e⁴).

Globally |C(π+e)| ≤ 3 e²/8 and C(2π+e) ≥ 1−3 e²/8.
For m = 4 and a common timing offset of 0.1 radians, numerical
quadrature gives about 3.00 × 10⁻¹¹ of the original pair moment near
hiding and 98.51% near return. A subset missing only one control retains
about 0.234% near hiding. The high-order suppression is specific to
readouts missing many controls.

## Rate mismatch

For constant rates ω_j replace z_j′ by ω_j and multiply its contribution
to x′ by ω_j. Each factor is now C(ω_j t). If the advances differ from
odd multiples of π by e_j, the pair leakage fraction is bounded by
∏_j min(1,3e_j²/8). Near even multiples of π it is at least
1−(3/8) Σ_j e_j² when the latter is positive. More controls can make
hiding less sensitive to timing error while narrowing the return window.
For equal small errors the return fraction at e = c/√m tends to
exp(−3c²/8). These are bounds under a supplied rate law, without a
synchronisation mechanism.

[Lean](PhaseEcho.lean) addresses composition, velocity, half and full
period positions and the single-control cancellation integral.
[Tests](test_phase_echo.py) check the solution, derivatives, marginal
integration and timing estimates. The ensemble and asymptotic claims
are analytical.

## Which observers lose the signal at prime rates?

Write U = f + i g. Use the uniform circle mean for squared norms and
write f_t(z) = f(z−t). The two components have equal squared norm 1/2
since C(π) = 0, f is π-periodic and g changes sign under a half-turn.
For every real advance t,

    (3/8 − 9π²/256)(1 + cos t) ≤ C(t) ≤ 1 − (3/8)(1 − cos t).

To see this, the sine coefficient of g is twice the mean of
√3 sin² z / √(1+3 sin² z), hence at least √3/2. Its cosine coefficient
vanishes by oddness. Projecting g ± g_t onto the first harmonic gives
squared norm at least (3/4)(1 ± cos t). The minus case in
2(1−C(t)) = ‖g−g_t‖² + ‖f−f_t‖² proves the upper bound.

For the lower bound use 2C(t) = ‖g+g_t‖² − ‖f−f_t‖².
The two second derivatives above give
‖f′‖² = (−C″(0)−C″(π))/2 = 9/64 by integration by parts.
Write δ for distance to the nearest odd multiple of π. Integrating
the derivative and applying Cauchy–Schwarz gives
‖f−f_t‖² ≤ (9/64)δ² by π-periodicity. Concavity of sine on [0,π/2]
gives δ² ≤ (π²/2)(1+cos t). This proves the claim. The lower coefficient
is positive, so only odd half-turns give zero and only whole turns give one.

With at least two distinct rates log p for primes p, at any positive
time at most one control can hit an integer multiple of π. Two hits
would imply b log p = a log q for positive integers a,b, hence p^b = q^a.
[Lean](PhaseEcho.lean) checks this arithmetic obstruction in `separate`.
The contrast inequalities and statistical consequences are paper proofs.

* At an odd half-turn of one control, the x,y pair loses all sign
  information. Observing x,y and that control restores some information
  because the product over the remaining controls is strictly positive.
  With two or more controls this is still a proper subset.
* At every other time with no odd half-turn, the pair itself retains
  some information. Thus complete hiding from every proper subset
  never occurs, and the pair never returns exactly to its initial law
  at positive time. The same argument works for pairwise irrational
  rate ratios. Primality is sufficient here.

## Finite observations can miss the difference

For m positive rates and integer Q ≥ 2, take the fractional parts of
k ω_j/ω₁ for j = 2,…,m and k = 0,…,Q^(m−1). Partition the unit cube
into Q^(m−1) equal boxes. Subtract two indices in the same box to get
a positive k ≤ Q^(m−1). At time 2πk/ω₁ the first control returns and
every other phase misses a whole turn by at most 2π/Q. Hence the pair
fraction F satisfies 1−F ≤ 3π²(m−1)/(2Q²) by the timing bound and
0 ≤ C ≤ 1. Without exact recurrence these times have an unbounded
subsequence, since finitely many positive indices have a positive
minimum worst phase error.

For a fixed sign, the total variation distance between the initial
and returned pair laws is exactly a(1−F)/π by integrating |cos|.
For N independent snapshots it is at most N times that by telescoping
the product densities. Any decision rule with equal prior odds has
success at most 1/2 + Na(1−F)/(2π), by the definition of total variation.
This concerns independent preparations observed at the same elapsed
time. A continuous history or access to controls changes the experiment.

For log 2, log 3, log 5, quadrature at the first half-turn of the slowest
control gives factors approximately 0, 0.570 and 0.706. After 1,783
whole turns of that control, F ≈ 0.997849.

For 100 independent pair snapshots, success stays below 53.5% even
without trusting quadrature. The [rational check](test_phase_echo.py)
encloses log p via the first 32 terms of 2 Σ x^(2j+1)/(2j+1),
x = (p−1)/(p+1), bounding the tail by 2x^65/(65(1−x²)).
The other two controls miss turns 2826 and 4140 by less than 0.0119
and 0.0023 cycles respectively. Converting cycles to radians in the
timing bound, the excess success over chance is at most
75π(0.0119² + 0.0023²) < 0.035 using π < 22/7.

## One retained bit changes the experiment

Suppose the observer now sees the same preparation twice. With equal
prior odds the second observation is either an exact replay of the
initial state or the state after the 1783-turn interval above. The
observer has no time label or access to the controls. Compare two
readings of the same fixed binary sensor and report motion iff they
differ. This is a different experiment from independent pair snapshots.

Let X = n x modulo 2π and A = h/2. Integrating out y makes X uniform
and independent of all controls, for either sign. Its increment is

    D = Σ_j [A(z_j+d_j) − A(z_j)]

where d_j are the angular residuals. For a sensor whose positive region
is a union of at most B circular intervals, the conditional flip
probability is at most min(1,B|D|/π). Indeed each of at most 2B endpoints
sweeps an arc of length |D|, and every change must cross an endpoint.
When B|D| ≤ π the arcs are disjoint up to endpoints for sign(sin(BX)).
This sensor therefore maximises the flip probability over this class
whenever the inequality holds almost surely. The probability of a flip
is the same as the total variation distance between the two bit-pair
laws, since each diagonal mass can only decrease relative to replay.

### A quantitative separation

Take B = 20 and the same log-prime rates. The first control returns
exactly. Write d,e for the residuals of the other two. The rational
log bounds give 0.0118 < |d|/(2π) < 0.0119 and |e|/(2π) < 0.0023.
[Lean](PhaseEcho.lean) proves the single-control Lipschitz bound and
20|D| < π from these upper bounds in `displacement` and `noWrap`.

Since the e increment is independent with mean zero, conditioning on
the d increment gives E|D| ≥ E|A(z+d)−A(z)|. Put s = |d|. Shifting to
the midpoint, the difference A(z+s/2)−A(z−s/2) has the sign of cos z
by monotonicity of arctan. On the positive semicircle the two integrals
cancel except for the end arcs. Half-turn antisymmetry then gives

    E|A(z+d)−A(z)| = (2/π) ∫_{−s/2}^{s/2} arctan(√3 cos u) du.

On this arc cos u ≥ 1−u²/2 > 0.99. Concavity of arctan on the positive
axis gives arctan(√3 cos u) ≥ (π/3) cos u. Consequently

    P(flip | motion) ≥ (20/π) · 0.99 · 2s/3 > 0.31.

Replay never flips. Success therefore exceeds 65.5% with one stored
bit and one fresh bit. Quadrature suggests 66.23%. This detects drift
without recovering the sign S. The angular sensor has 40 boundaries
in X, hence 40n in x. The result assumes noiseless readings.

### A general resolution cost

For m controls put L = Σ |d_j|. Every fixed B has flip probability at
most B√3 L/π, tending to zero at increasingly close returns. Conversely,
if 0 < L ≤ 0.08, choose B = floor(π/(√3 L)). The same argument with
the largest residual (at least L/m) yields flip probability at least
0.99/(3√3 m), since floor(r) ≥ r/2 for r ≥ 1. Thus for fixed m, order
1/L intervals are necessary and sufficient for a nonvanishing advantage
in this repeated binary sensor class. The sensor can be set using
the proposed return interval before either observation. The statistical
and resolution arguments here are analytical, outside the Lean checks.

[Independent measurement noise](ECHO_NOISE.md) gives a dimension-uniform
resolution law for the repeated phase experiment.
