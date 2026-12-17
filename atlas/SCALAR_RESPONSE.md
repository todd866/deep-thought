# Can a single response inherit the matrix multiplication exponent?

Yes, for one explicit family of exact arithmetic problems. The hypothesis
about proteins needs a separate link to that family.

Take three populations of n variables with reciprocal coupling blocks
A, B, C. In the first layer sum all weighted three-step returns through
the other two layers in both orders. The answer is twice

    F(A,B,C) = Σᵢⱼ (AB)ᵢⱼ Cᵢⱼ.

[ScalarResponse.lean](ScalarResponse.lean) checks the two directions,
single-entry selection, the exact perturbation identity
F(A,B,C+tEᵢⱼ)−F(A,B,C) = t(AB)ᵢⱼ and a separable counterexample.
The quantity is a weighted closed-walk statistic. No dynamical evolution,
physical measurement or persistent correlation is implicit in its definition.

**Unrestricted family.** For an exact formal arithmetic circuit computing
F with all three blocks variable, differentiating with respect to C gives
the entire product AB. [Baur and Strassen](https://web.vu.lt/mif/s.jukna/tropical/Baur-Strassen.pdf)
supply the constant-factor arithmetic circuit overhead for simultaneous
first derivatives. Conversely multiplying A and B followed by a scalar
contraction costs the product plus O(n²) operations. In the corresponding
division-free formal model over the reals this transfers the exponent
reported in the [November OpenAI preprint](https://github.com/openai/math/blob/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/README.md).
The transfer uses the circuit, not experimental access to a scalar black
box. The local Lean file proves the identities only.

**Restricted family.** If Cᵢⱼ = uᵢvⱼ is supplied in factored form,
F = Σₖ (Σᵢ uᵢ Aᵢₖ)(Σⱼ Bₖⱼ vⱼ). This takes O(n²) work for arbitrary dense
A and B. Even the unrestricted scalar can be evaluated this way on a
single rank-one query. The difference lies in the family of independently
variable inputs an implementation must support.

**Biological interpretation.** [Brüschweiler, Konrat and Tollinger](https://pubmed.ncbi.nlm.nih.gov/23651431/)
report structural and dynamical coupling between sites in KIX. That
supports the relevance of collective internal dynamics to a functional
response. It does not identify this polynomial, a quantum speedup or an
asymptotic law. For a proposed mapping specify what n counts, which
couplings vary independently, the response observable, accuracy and the
resource being measured. A simulation's arithmetic count need not track
a molecule's elapsed time, energy or reset cost. A fixed molecule has no
asymptotic exponent in isolation.

## The same response from equilibrium and reversible motion

The physics dossier's elastic example has energy

    E = (‖x−Ay‖² + ‖y−Bz‖² + ‖z‖²)/2 − fᵀz.

Completing the square gives a unique minimizer (ABf,Bf,f) and minimum
−‖f‖²/2 for arbitrary real A and B. Thus the displacement can change
while the value of the minimized energy reveals nothing about A or B.

Use a different system with the same two blocks. Set

    W = [0   A   C ]
        [Aᵀ  0   B ]
        [Cᵀ  Bᵀ  0 ]
    q(t+1) = W q(t) − q(t−1).

It is reversible by interchanging the previous and next positions.
For consecutive p,x the quantity ‖p‖²+‖x‖²−pᵀWx is conserved. If the
absolute row sums are at most one it bounds half the sum of squared
norms, so all iterates are bounded. The identities hold without this
sufficient stability condition. A common small scaling can enforce it,
scaling the two-step response quadratically and the triangle sum cubically.

Start with q(−1)=0 and q(0)=(0,0,f). The first layer reads Cf at step one
and ABf at step two for **every C**. The two-step output equals the first
elastic equilibrium block. This is an equality of observations under two
different laws. The recurrence does not minimize the displayed energy.
For A=1/4, B=1/3, f=1 and C equal to −1/5, 0 or 1/5, all three systems
give 1/12 at step two despite different first readings.

A separate protocol starts each first-layer coordinate in turn at unit
amplitude with all other entries and previous positions zero. Sum the
returns to the launched coordinate at step three. Since q(3)=(W³−2W)q(0)
and W has zero diagonal, the sum is 2F(A,B,C). In the scalar examples it
is −1/30, 0 and 1/30 respectively. [Lean](PulseReturn.lean) checks the
recurrence identities, energy estimates and equilibrium comparison.
[Exact tests](test_pulse_return.py) exercise both protocols.

### Why the protocol needs multiple inputs

If the blocks are hidden and only first-layer initial displacements are
available with zero previous position, n launches suffice and fewer cannot
guarantee the exact summed return. Run any deterministic adaptive strategy
on W=0. For fewer than n launches there is a unit vector u orthogonal to
all the chosen inputs. Set A=B=C=εuuᵀ for 0 < ε ≤ 1/(2n). Absolute row
sums are at most one. Each launch lies in the kernel of W, so the entire
trajectory agrees with the zero system, even if every coordinate is read
forever. The strategy therefore chooses the same subsequent queries.
Yet the summed return is 2ε³ instead of zero. Lean checks the kernel
trajectory identity. The adversary argument is on paper.

This lower bound counts independent launches under the stated access
rules. The formal arithmetic exponent counts operations on the supplied
arrays. Neither is a molecular speed or proof of a biological mechanism.

## An all-time ambiguity and its resolution

[PulseAlias.lean](PulseAlias.lean) compares two reversible systems with
the same A,B and opposite outer coupling C. Set J = diag(I,−I,I). Then
W(−C) = −J W(C) J. For every third-layer launch (0,0,f) with zero
previous position, induction gives

    q_{−C}(t) = (−1)^t J q_C(t).

Thus every coordinate square agrees at every step, even if the input f
changes between runs. Signed readings on the outer layers agree at all
even steps. The signed third-step protocol above uses different access.
Squaring does not describe coherent sums of coordinates or correlations
between adjacent times. The ambiguity concerns these specific readings.

An active comparison breaks it. Keep the unknown system fixed and
launch (0,g,f) and (0,−g,f). At first-layer site i let r = (Ag)ᵢ be
calibrated with known sign. The difference of first-step squares is

    (r + (Cf)ᵢ)² − (−r + (Cf)ᵢ)² = 4r(Cf)ᵢ.

Choose f to be coordinate j and divide by 4r to recover Cᵢⱼ if r ≠ 0.
A single g giving nonzero references across all rows permits recovery
of the full matrix in 2n launches with simultaneous first-layer readout.
If each square has absolute additive error at most ε, the recovered entry
has error at most ε/(2|r|) assuming exact reference calibration. Opposite
errors attain the bound in the additive error model. [Tests](test_pulse_return.py)
exercise that equality.

The reference matters because it introduces a cross term into the
observable. A longer record from the original input family cannot recover
that distinction. The derivation concerns a discrete linear network,
with no assumptions of entrainment, biological implementation or quantum
advantage.

## When the indirect path provides its own reference

[ContinuousPulse.lean](ContinuousPulse.lean) assumes a six-times continuously
differentiable motion near launch with q″ = (W − dI)q, initial displacement
(0,0,f) and zero velocity. At first-layer site i write u = (Cf)ᵢ for the
direct response and v = (ABf)ᵢ for the indirect response. Squared displacement
J satisfies, at launch,

    J⁽⁴⁾ = 6u²
    J⁽⁶⁾ = 30u(v − 2du)
    u = (J⁽⁶⁾ + 10d J⁽⁴⁾)/(30v)   when v ≠ 0.

Known d and calibrated v let one exact trace recover a signed direct
response. Reversing C changes the sixth derivative by 60uv. Taylor expansion
then gives J_C(t) − J_−C(t) = uv t⁶/12 + o(t⁶). Halving the early observation
time reduces the leading contrast by a factor of 64. This last asymptotic
interpretation is on paper. Recovery from noisy samples remains open.

Even the discrete recurrence with W replaced by W − dI has step-two
displacement v − 2du, giving squared contrast −8duv by expansion. At d = 0
the original discrete ambiguity survives. The continuous contrast survives
even at d = 0 when uv ≠ 0. These are different dynamics. Neither result
assumes a particular microscopic implementation or a computational exponent.

## How long can a bounded-error observation hide the sign?

Fix two calibrated candidate traces p and m. Allow arbitrary additive
errors bounded by ε at each sample, including correlated errors. A common
record exists exactly when every sampled gap is at most 2ε. The pointwise
midpoint witnesses ambiguity even for a continuum of observation times.
One larger gap excludes every common record. Equality still permits one.
[PulseNoise.lean](PulseNoise.lean) proves this criterion and the following
window claims conditional on the indicated remainder bound.

### A uniform remainder estimate on paper

For either K = W − dI, bound the maximum absolute row sum by L and the
initial infinity norm by F. From rest the solution is the convergent
series Σ Kʲ q(0) t²ʲ/(2j)!. Put x = Lt² ≤ 1. Each coordinate term has
magnitude at most F xʲ/(2j)!. Multiplying two absolutely convergent
series bounds the degree 2k intensity term for k ≥ 1 by
F² xᵏ 2^(2k−1)/(2k)!, using the sum of even binomial coefficients.
The two traces agree through degree four. Their degree six difference is
uv t⁶/12 by ContinuousPulse. Starting at k = 4 the majorant ratio is
at most 4/90. Summing both tails gives

    |p(t) − m(t) − uv t⁶/12| ≤ 2 F² x⁴ (128/8!) / (1 − 4/90)
                              ≤ F² x⁴/150.

### A stable three-site example

Take A = B = f = 1, C = ±1, d = 3, hence u = v = F = 1 for the positive
candidate and L = 5 for both. With ε = 10⁻⁸ in dimensionless intensity
units, every sample set in [0, 1/20] admits a common record. Including
t = 1/10 guarantees distinction, since the lower gap bound there is
1/24000000 > 2ε. These windows bracket the transition without locating it.

For an independent check, write J for the all-ones matrix and D for
diag(1,−1,1). Then K₊ = J − 4I and K₋ = D(−J − 2I)D. Projecting onto
the constant vector and its orthogonal complement gives first coordinates
(cos t − cos 2t)/3 and (cos(√5 t) − cos(√2 t))/3. Both motions are stable.
[Exact rational tests](test_pulse_noise.py) enclose their squares at both
endpoints by alternating series. The window result concerns worst-case
errors. Independent repeated measurements with a known noise distribution
pose a different inference problem.

### Direct Lean proof for the explicit traces

[CosineWindow.lean](CosineWindow.lean) proves both windows for the cosine
formulas without a remainder hypothesis. It uses the negative of the second
amplitude above, which has the same square. On the early interval the
amplitudes in this convention differ by at most 1/200000 and their sum
has magnitude at most 3/1000. At 1/10 their difference is at least
1/200000 and their sum is at least 9/1000. Multiplication bounds the
intensity gap on opposite sides of the 2ε threshold. The tighter late
bound uses the sine estimate at half the angle.

The proof quantifies over any indexing type and sampling map. The general series bound above remains a paper argument. The sample parameter is
supplied by the model, so these windows alone do not derive a clock.

### From a signed loop to a noisy record

[ThreeSite.lean](ThreeSite.lean) constructs two motions of the original
three-layer network. For sign s, put k = 3 − 2s, l = 3 + s, and
w(r) = cos(√r t). The displacements are

    x = (w(k) − w(l))/3,    y = s x,    z = (w(k) + 2w(l))/3.

Lean checks all three equations for both signs, the launch (0,0,1),
zero initial velocity and the two observation windows for x². Direct
substitution bypasses the spectral derivation. These are explicit
solutions. No uniqueness theorem is needed for this existence result.

The signed loop product W₀₁ W₁₂ W₂₀ equals s. Under any invertible
diagonal coordinate change each edge gains a factor gᵢ/gⱼ and the three
factors cancel. Thus the ambiguous early record can hide a genuine
difference in the signed couplings even after allowing arbitrary local
rescaling. The underlying unsigned triangle is the same in both models.
The late sample distinguishes this calibrated pair only.

## When no observation window is long enough

[PairedLoop.lean](PairedLoop.lean) doubles each of the three sites. Each
link block B(r) has diagonal 1/4 + r/2 and off-diagonal 1/4 − r/2.
The two adjacent links use B(1), the closing link uses B(r), and the
restoring coefficient is 3. For |r| ≤ 1 the absolute off-diagonal row
sum of the six-site generator is at most 2. Symmetry and strict diagonal
dominance give stable oscillations. At r = ±1 every cross-layer edge
is present. A triangle through the first site of each pair has product
(3/4)²(1/4 + r/2), so changing r survives local coordinate rescaling.

**Equal launch.** Every block acts by 1/2 on equal pairs. Starting the
last pair at (1,1) from rest excites only this common subspace. Lean
constructs the same signed trajectory at all six sites for every real r.
Perfect observation over all time leaves a continuum of candidates.

**Unequal launch.** For last-pair displacement (a,b), write J₀,J₁ for
the two first-layer squared displacements, with derivatives at zero.
Lean proves for every motion in the family

    (J₀ + J₁)⁽⁶⁾/30 + (J₀ + J₁)⁽⁴⁾ = (a+b)²/16 + r(a−b)²/2
    (J₀ − J₁)⁽⁴⁾ = 3r(a+b)(a−b).

Thus any known a ≠ b identifies r from exact traces. Near equal launch
with fixed nonzero sum, the difference statistic retains linear sensitivity
while the summed statistic has quadratic sensitivity. At a = −b the
difference statistic vanishes. For (1,−1) and r = ±1 the earlier
single-site 0.1 sample guarantee at error 10⁻⁸ still holds. The two
launches (1,1) and (1,−1) have equal squared norm. Changing the relative
sign determines which subspace is excited. No noise guarantee for an
arbitrarily small imbalance follows from the derivative formulas.

[Exact tests](test_paired_loop.py) compute derivatives from the six-site
matrix and independently check the summed statistic and edge support.

### An equal-energy comparison at one sensor

[MixedProbe.lean](MixedProbe.lean) superposes the checked motions. Launch
(c+d,c−d) from rest. The squared norm is 2(c²+d²). The restoring term
gives initial potential energy 3(c²+d²) because only the last layer is
displaced. Compare r = +1 and r = −1 at the first site of the first pair.

| Launch | Site intensity record | Absolute error per sample | Guarantee |
| --- | --- | --- | --- |
| (1,−1) | Arbitrary samples in [0,0.05] | 10⁻⁸ | A common record exists |
| (7/5,1/5) | One sample at 0.05 | 6 × 10⁻⁷ | No common record exists |

Both launches have energy 3 in these units. The factor 60 compares
certified error levels. Neither threshold is claimed sharp. Input
calibration and sampling time are exact. Both cases use the same
bounded additive error model as above.

The common displacement X equals (w(2) − w(7/2))/3. Let P and −M be
the first-site displacements under the pure opposite launch in the two
networks. The mixed intensity gap is

    (cX + dP)² − (cX − dM)² = 2cd X(P+M) + d²(P²−M²).

The first term requires both modes. It carries a sign that squaring a
pure displacement loses at leading order. The common mode alone conveys
no distinction. Interference makes that mode useful as a reference.
[Independent interval arithmetic](test_pulse_noise.py) encloses the
mixed gap between 1.2 and 1.6 × 10⁻⁶ at 0.05.

### Optimal single-sample contrast

[OptimalProbe.lean](OptimalProbe.lean) fixes the sensor, sampling time and
two candidate networks above. Allow all last-pair launches from rest with
squared norm 2, equivalently c²+d² = 1. Set A = X(P+M), B = P²−M².
The greatest absolute intensity gap is

    L = (|B| + √(B² + 4A²))/2.

For L > 0 the upper bound follows by completing the square using
L² = |B|L + A². Normalise (A,L) to unit length and reverse the first
component when B < 0 to attain the bound. If L = 0 every launch ties.
The pure opposite launch is optimal exactly when A = 0. This includes
times when the common displacement vanishes and times when the signed
responses coincide. At error ε ≥ 0 a separating launch exists exactly
when 2ε < L. At equality a shared midpoint remains possible.

At t = 0.05 the earlier (7/5,1/5) launch achieves between 95.9% and 96.0%
of this maximum. This numerical bracket is an [exact rational interval
test](test_pulse_noise.py), separate from the Lean optimisation. It bounds
the positive root by evaluating the quadratic on either side. The ratio
measures contrast, with no claim about energy efficiency in other tasks.

### A decision without a timestamp

[EventReadout.lean](EventReadout.lean) uses the same (7/5,1/5) launch and
two simultaneous first-layer intensities. Each has absolute error at most
ε = 1/8000000. Subtract the second reading from the first. Record + if
the result exceeds 2ε, record − if it is below −2ε, otherwise wait.
Keep the first decision. The decoder receives no time values.

The true differences are (48/25)XP and −(48/25)XM respectively, using
the amplitude notation above. They have opposite weak signs throughout
[0,0.05]. In [0.04,0.05] both magnitudes exceed 4ε. Hence the rule
cannot issue a wrong decision during the early interval and must decide
on a sample in the smaller interval. At launch the two models permit
the same record with difference exactly 2ε. A smaller symmetric threshold
would risk a false decision. The first-write theorem permits any finite
prefix of valid early samples and an arbitrary suffix after the guaranteed
sample. Retention comes from the explicit latch in the decoder.

Timing still matters. If recording starts at t = 2, the positive candidate
has difference below −0.006 even without noise, certified by a separate
[rational cosine enclosure](test_pulse_noise.py). This falsifies unrestricted
use of the same rule. Synchronised sensors, bounded errors, launch
calibration and early access remain assumptions. The theorem derives
neither the sampling schedule nor thermodynamic irreversibility.

### Which oscillator agrees with which?

[SpatialReadout.lean](SpatialReadout.lean) takes two simultaneous
first-layer intensities and one middle-layer intensity. The middle reading
equals the first channel in the positive network and the second in the
negative network before noise. This equality follows from the checked
motions for every real time and both launch coefficients. With bounded
absolute errors e, accept only a unique match within 2e. This cannot
write a wrong sign. A true first-pair gap above 4e guarantees a decision.
The earlier window still works, and [interval checks](test_pulse_noise.py)
certify the same at t = 2 for both signs. Some samples require abstention.
With a symmetric launch the exact comparator waits forever.

The common motion uses frequencies √2 and √(7/2). The opposite motion
adds 1 and 2 in the positive network, or √5 and √2 in the negative one.
The frequency ratio in the common motion is √7/2. The matching relation
comes from network symmetry. As a separate control, the same comparator
works on squared sums and differences of cos t and cos 2t at π when a
third channel copies the designated channel. That control supplies the
copy explicitly. It tests the decoder alone. Neither construction shows
spontaneous locking, a growth of entropy, or a requirement for prime roots.

### What the irrational frequency ratio supplies

Take a section at each completed cycle of the √2 reference mode. In
turns, the other common mode advances by √(7/2)/√2 = √7/2 per crossing.
[PhaseReturn.lean](PhaseReturn.lean) proves this ratio irrational and
uses the circle rotation density criterion. Every nonempty open phase
window is reached within some finite number of crossings uniformly over
initial offsets. Indeed its backwards translates cover the compact
circle, so finitely many suffice. A harmonic ratio of 2 instead returns
to the same relative phase at every crossing.

There are two qualifications. Any irrational ratio gives this coverage.
Also every finite sequence of unwrapped phases at these crossings can be
approximated to any positive tolerance by a rational ratio with a
non-dense orbit. Density alone establishes neither entrainment nor
entropy production. The section presumes access to the reference phase.
One common mode may be in its target window while other modes are
unfavourable for the three-sensor decoder.

[Integer and rational checks](test_phase_return.py) bound the largest
circular gap among the first three offsets below 0.36 turns. They also
certify that 10415/7873 stays within five millionths of a turn of the
irrational trajectory through 1000 cycles and repeats after 7873 cycles.

### Joint recurrence and late starts

[JointReturn.lean](JointReturn.lean) proves that the three-sensor
comparison has decisive opportunities with bounded gaps for the checked
mixed launch. At each such time the same guarantee holds for both
candidate networks and all admissible errors. Earlier samples can
abstain safely by the all-time safety theorem.

The target requires both strict intensity margins simultaneously.
It is open in the product of phase circles, and the checked time 0.05
hits it. The proof covers the closure of the phase trajectory by
translates of that open target. Compactness gives finitely many shifts.
The span of those shifts bounds the wait from any starting time.
This argument requires a hit. It does not assert that the trajectory
visits arbitrary open sets or that oscillators become phase locked.

The discrete version applies to every fixed offset and regular step
0 < h ≤ 0.01 in model units. The extended integer grid intersects
[0.04,0.05], even if that intersection precedes actual observation.
The same compactness argument gives a future hit from every starting
index. The finite bound may depend on offset and step. The proof gives
no numerical size. Simultaneous samples, bounded errors and the exact
undamped motions remain assumptions. There is no timestamp input to the
comparison. A regular sampler still assumes a cadence.

The distinction for the prime-frequency hypothesis is concrete. A single
irrational ratio ensures exploration of every open arc on its section.
Recurrence of an already attained open joint condition uses compact
rotation alone. The proof also works for commensurate frequencies.

### Stability, recurrence and dephasing

[Dephasing.lean](Dephasing.lean) tests three meanings of stability.

* **Perturbation stability.** Rotate the nth planar coordinate through
  angle 4(n+1)t for every natural n. The flow is reversible. It preserves
  the squared distance of every pair of states in each coordinate,
  hence any uniform bound on these errors. It also restricts to bounded
  sequences. All frequencies are harmonics of one fundamental. There are
  infinitely many independently initialisable coordinates, though the
  orbit has only one fundamental frequency. This rules out any need for
  prime-rooted frequency selection for neutral stability. It says nothing
  about attraction or coupled code formation.
* **Convergence.** A continuous observable of a compact group rotation
  with a forward limit already equals that limit along the whole orbit.
  Otherwise disjoint neighbourhoods of a previous value and the limit
  contradict recurrence. This uses the rotation law. Reversibility alone
  does not imply the result.
* **Aggregate decay.** Start all cosines at one. For any countable
  frequency list and absolutely summable weights of sum one, the average
  exceeds every threshold below one arbitrarily late. For nonnegative
  weights this is a return arbitrarily close to one. This includes
  frequencies √p and does not require independence. In contrast, the
  uniform continuum of frequencies from 0 to 1 has mean sin(t)/t for
  t ≠ 0 and initial value one. It decays to zero by phase cancellation.
  This is loss of coherence in an observable, with no energy loss inferred.

The topology matters. The continuum mean on this trajectory has no
continuous representation on the full product of phase circles with
the product topology. Finite cosine sums with total weight one differ
from it by more than any threshold below one at arbitrarily late times.
The proofs do not claim the mean is discontinuous in stronger topologies,
or that every continuous frequency distribution behaves alike.

A narrower open question is whether arithmetic restrictions on resonances
improve retention of an input-dependent code under coupling and noise.
That needs a specified interaction, perturbation model, and retention
criterion. The independent rotations here provide a control.

### Prime roots and near resonance

[PrimeDetuning.lean](PrimeDetuning.lean) considers harmonics m√2 and
n√3, with positive integer orders. Write Δ = n√3 − m√2 and
S = n√3 + m√2. In these frequency units

    |Δ| S = |3n² − 2m²| ≥ 1.

Equality occurs at arbitrarily high orders. Start at (1,1) and update
(m,n) to (5m+6n,4m+5n). The quadratic form remains one. The first
pairs (11,9), (109,89), (1079,881) have gaps approximately 0.0321,
0.00324 and 0.000328. [Tests](test_phase_return.py) exhaust a small
band and check 24 steps by integer arithmetic.

A sum-frequency cap B keeps the separation at least 1/B. Without a cap,
for every finite T and positive error allowance, some distinct pair above
any requested order admits a common noisy cosine record throughout
[−T,T]. The pair depends on the horizon and tolerance. This uses equal
initial phase, unit amplitudes and arbitrary bounded additive errors.

Now posit a sinusoidal interaction with relative phase rate Δ − K sin θ.
A constant relative phase requires Δ = K sin θ. Any fixed K > 0 admits
such equilibria at arbitrarily high orders. For K = k/S with k ≥ 0,
arbitrarily high locked pairs exist exactly when k ≥ 1. Below one no
positive pair qualifies. At equality the ladder reaches sin θ = 1,
where the linear restoring slope vanishes. Existence alone gives no
capture or robustness guarantee. This interaction is an additional
model assumption. The six-site linear network does not generate an
unbounded sequence of harmonics by itself.

### Capture from a misaligned start

[PrimeCapture.lean](PrimeCapture.lean) gives explicit nonstationary
solutions on the ladder ΔS = 1 for the assumed relative-phase law
θ′ = (1 − k sin θ)/S with k > 1. Put

    h = √(k²−1),  a = k−h,  b = k+h.
    a < x < b,   r = (x−a)/(b−x),   w(t) = r exp(−ht/S).
    θ(t) = 2 arctan((a+bw(t))/(1+w(t))).

The solution starts at 2 arctan x, decreases strictly and tends to the
locked phase 2 arctan a. At every finite time it remains above the limit.
These conditions give a sufficient interval of initial phases. The
proof does not classify all solutions or cover the critical case k = 1.

Fix k and x. Changing S rescales the entire trajectory in time by S.
The exponential weight falls by a factor of e in S/h time units.
For k = 5/4 this takes about 4.20, 41.53 and 411.07 model units for
(1,1), (11,9) and (109,89). Closer matches along this ladder come
with weaker coupling and slower capture. [Numerical integration](test_phase_return.py)
checks nine trajectories using the original frequency difference.

The attraction comes from phase-dependent feedback in the posited law.
The earlier compact rotation argument requires rigid phase translation,
which fails here. No microscopic derivation of this feedback, noise
tolerance or permanent physical registration follows from this calculation.

### Phase capture as a projection of reversible motion

[CaptureLift.lean](CaptureLift.lean) realises the phase equation in a
two-coordinate linear system. In the chart q ≠ 0 take θ = 2 arctan(p/q).

    q′ = (kq − p)/(2S),     p′ = (q − kp)/(2S)
    θ′ = (1 − k sin θ)/S.

Swapping q and p and reversing time preserves the equations. For any
two solutions the signed area q₁p₂ − p₁q₂ is constant. For k > 1
use the same a,b,r as above and v = (b−a)/(2S). The explicit solution

    q = exp(vt/2) + r exp(−vt/2)
    p = a exp(vt/2) + br exp(−vt/2)

has the previously checked phase trajectory. Its angle converges
strictly from above while q grows without bound. The chart is valid
throughout this solution since both terms in q are positive.

The area identity quantifies the cost in dynamic range. If two positive
q coordinates are both bounded by B, the absolute initial area cannot
exceed B² times the separation of their slopes p/q. A fixed bound
therefore prevents noncollinear initial states from reaching arbitrarily
close slopes in this realisation. [Exact test](test_phase_return.py)
checks area and slope separation for rational points along two orbits.

This is an existence construction with a hyperbolic linear system.
Reversibility and area conservation permit apparent phase attraction.
The growing coordinate rules out interpreting this example as stable
bounded storage. The equations assume a time parameter and the chosen
linear generator. They do not derive microscopic interactions or a
thermodynamic cost.

### Bounded transport with the same phase readout

[TravelCapture.lean](TravelCapture.lean) replaces the saddle by a real
field on the whole line. Translate the pulse

    F(x,t) = r exp(−|x+vt|),    v > 0.

Translation is invertible. The squared L² norm is r², the squared
distance between two amplitudes r,s is (r−s)², and every point has
magnitude at most |r|. Every fixed location tends to zero while the
moving centre x = −vt recovers r exactly. Energy here refers to the
chosen squared norm.

Divide the integral over [0,1] by 1−exp(−1). For t ≥ 0 this sensor reads
w = r exp(−vt) exactly. Applying the same angle formula from PrimeCapture
therefore reproduces its capture trajectory. For v = (b−a)/(2S), ab = 1
and positive r,S with b > a, the phase obeys the earlier differential
equation for t > 0. The pulse shape and nonlinear sensor are specified,
so a measured phase alone cannot identify the dynamics that produced it.

The resource is unbounded travel on a noncompact line. Translation
carries a fixed profile away without splitting it into additional modes.
The model does not establish that a bounded physical domain can supply
this resource. It prescribes the time parameter, propagation speed and
initial profile. It contains no energy erasure or spontaneous interaction
between independent oscillators.

### A bounded interval can hide structure at finer scales

[ModeCapture.lean](ModeCapture.lean) uses a two-component field on [0,1].
Each location rotates at angular frequency πx. For uniform initial data
the solution, written in complex notation, is

    F(x,t) = r exp(iπtx).

The flow is reversible and preserves amplitude pointwise. Its squared
integral norm is r² and squared separation between amplitudes r and s
is (r−s)². Its spatial derivative has magnitude |r|π|t|, finite on every
bounded time interval and unbounded over the full forward orbit for r ≠ 0.
This is phase mixing by independent rotations, with no nonlinear cascade.

At integer n ≥ 0 the real inner product with exp(iπkx) is r for k = n
and zero for every other nonnegative integer k. A matched measurement
recovers r. A fixed bank of modes 0 through K−1 goes silent at n ≥ K.
A weighted sum with coefficients exp(−vk) gives exactly r exp(−vn).
The earlier angle formula therefore reproduces the sampled locking
trajectory. Both the exponential weights and the angle map were chosen
for this purpose. The proof does not interpolate the readout between
samples or derive the sampler from the field.

On paper, for v > 0, the weighted sum is also the real part of a single
integral of F(x,n)/(1−exp(−v)exp(−iπx)) on [0,1]. The geometric expansion
converges uniformly since the ratio has modulus exp(−v) < 1.
[Quadrature tests](test_mode_capture.py) check this separate formula.

A uniform point grid behaves differently. At j/N the entire vector field
repeats after 2N time units, even though its gradient has grown from zero
at launch. A finite set of mode integrals and a finite set of point
samples can therefore report silence and exact recurrence respectively
on the same orbit. The construction uses unbounded spatial resolution.
It supplies no estimate for three-dimensional Navier–Stokes stretching.

### Reversal separates fine structure from diffusive loss

[DiffusiveEcho.lean](DiffusiveEcho.lean) adds diffusion to the rotating
field. In complex notation the two real equations are

    F_t = i s π x F + ν F_xx.
    F(x,t) = r exp(−νπ²(k²t + ks t² + s²t³/3)) exp(iπ(k+st)x).

Lean verifies the PDE pointwise and the derivative of the squared norm
on [0,1], equal to −2ν times the spatially constant squared gradient.
These are whole-line formulas measured on a unit segment. No periodic
or homogeneous Neumann boundary condition is imposed on that segment.

Start at k = 0, rotate with s = 1 for T, then with s = −1 for T while
keeping diffusion positive. At the switch both fields agree. At 2T
the spatial phase is uniform and the amplitude is

    r exp(−2νπ²T³/3).

Zero diffusion restores the original signal exactly. At positive
diffusion, cutting ν by eight doubles the duration of each leg at fixed
echo amplitude. Reversing the rotation does not invert diffusion.

On the forward leg let G = |F_x|. Lean verifies the sharp inequality

    ν² G⁶ ≤ r⁶ π² exp(−2)

for ν,t ≥ 0, with equality when νπ²t³ = 1. For ν > 0 the peak therefore
scales as ν^(−1/3) at fixed nonzero r. At that switch time the echo
amplitude fraction is exp(−2/3), about 0.513. This bound deteriorates
as ν falls and addresses this linear solution only. It does not control
nonlinear vortex stretching. [Independent checks](test_mode_capture.py)
use finite differences for both signs and quadrature of the loss.

### A shear solution with genuine vortex stretching

[ShearStretch.lean](ShearStretch.lean) checks smoothness, incompressibility
and all three unforced momentum equations with constant pressure on ℝ³.
Use dimensionless coordinates and viscosity ν ≥ 0.

    A(t) = exp(−ν(t+t³/3))
    u = (0, −x, A(t) cos(y+tx)).

The shear transports the phase. Its longitudinal wavenumber contributes
the extra linear term in the damping exponent compared with DiffusiveEcho.
Write ω = curl u. Along a trajectory x stays fixed and y = y₀−tx.
The vertical displacement drops out because the field is independent of z.

    ω · ((ω · ∇)u) = t A² sin²(y₀)
    D(|ω|²/2)/Dt = [t − ν(1+t²)²] A² sin²(y₀).

Thus stretching is strictly positive at y₀ = π/2 for every t > 0.
The material derivative is nonpositive everywhere for all t ≥ 0 exactly
when ν ≥ 3√3/16. At equality the bracket vanishes at t = 1/√3.
Below this threshold there is transient growth for positive viscosity,
yet the explicit solution is smooth. [Independent Cartesian finite
differences](test_shear_stretch.py) check the equations, the curl
contraction and both sides of the threshold.

This is a three-component flow depending on two spatial variables.
The vertical wave cannot change the background shear. The unbounded
linear shear has infinite total energy on ℝ³. The viscosity threshold
depends on the chosen scales and solution. The result supplies a test
case for criteria involving stretching and diffusion, with no general
regularity conclusion.

### Three-dimensional periodic comparison

[PeriodicStretch.lean](PeriodicStretch.lean) uses the equal-coefficient
ABC flow on a 2π-periodic cell, with d = exp(−νt),

    u = d (sin z + cos y, sin x + cos z, sin y + cos x).

Lean checks smoothness, periodicity, finite cell energy, divergence zero,
curl u = u and all three momentum equations. The pressure differs from
−|u|²/2 by a spatial constant. This Beltrami structure lets pressure
cancel advection exactly. The spatial pattern persists while d decays.

Let E = |curl u|²/2 = |u|²/2 and P denote vortex stretching contracted
with vorticity. The checked identities and bound give

    D E/Dt = P − 2ν E,       P ≤ 2√2 d E.
    P(t,0,0,0) = 3d³,       P(t,x+π,y+π,z+π) = −P(t,x,y,z).

Integrating the paired identity by periodic translation gives zero net
stretching on the cell. The integration step is a paper corollary.
The local material derivative is nonpositive at all forward times
and positions exactly when ν ≥ √2 in these units. Sharpness comes
from approaching x = y = z = −π/4 along the diagonal at launch.
The stagnation point itself has zero production.

[GrowthWindow.lean](GrowthWindow.lean) sharpens this to each instant.
A point with positive material enstrophy growth exists exactly when
ν < √2 exp(−νt). For positive viscosity this is equivalent to
t < log(√2/ν)/ν. At equality no point grows. At the origin stretching
remains strictly positive for every finite time. Paired material rates
sum to −4ν times the local enstrophy density. The threshold concerns
existence somewhere in the cell, with no claim that a single tracer
stays in a growth region throughout the window.

[Independent tests](test_periodic_stretch.py) difference the velocity
and pressure, check the sign pairing and probe both sides of the
threshold. This special solution supplies a finite-energy periodic
control with simultaneous local amplification and global cancellation.
The balance is present from launch. No mechanism for forming or
recovering it under general perturbations is assumed or proved.

### A perturbation that preserves cancellation only at launch

[BrokenPair.lean](BrokenPair.lean) changes only the coefficient of sin z
in the first velocity component from 1 to 1+e. Every starting field
still reverses under a (π,π,π) translation. The initial pressure is
−(sin z cos y + (1+e) sin x cos z + sin y cos x). The first derivative
required by the periodic equations is

    u′(0) = −νu(0) + N,
    N = −e (sin y cos z, sin z cos x, 0).

Lean checks the momentum equations at launch and the divergence of the
affine extension u(0)+t u′(0). The extension is a first-order calculation
only. Its diagonal Jacobian entries vanish. The stretching contraction
is cubic in the other entries. The initial pairing holds everywhere,
but for the origin and its translate the derivative of the pair sum
is 4e(1+e). At e = −1 this pair misses the loss of symmetry. For all
nonzero e the x velocities at (0,π/2,0) and its translate both have
derivative −e. Hence the initial velocity sign relation cannot persist.

**Cell average.** [CellDrift.lean](CellDrift.lean) proves the exact
normalised integral of stretching over the periodic cell for the affine
velocity extension. It is

    P_aff(t) = (e²/2) t (1 − νt)².

The proof averages four quarter-period translates of the integrand
on each axis. Periodicity preserves the integral under translation.
The cubic terms reduce using sin² + cos² = 1. Lean then gives
P_aff′(0) = e²/2. When e = −1 the selected pair has zero drift
while the whole cell has drift 1/2.

For a smooth periodic solution sharing this initial velocity and time
derivative, differentiation under the integral gives the same initial
drift. That transfer is a paper argument. The [exact quadrature
tests](test_broken_pair.py) also check the affine formula independently
by polynomial interpolation. The second derivative for the actual
equations is different, as detailed below.

An independent derivation uses the periodic energy balances. Write
A = −Δ, use the mean inner product, and set D = ⟨u,(A−I)u⟩/2.
Then D′ equals mean stretching minus ν⟨Au,(A−I)u⟩. Initially Au = u,
so the viscous difference and its derivative vanish by self-adjointness.
Thus the initial derivative of mean stretching equals

    D″(0) = ⟨u′,(A−I)u′⟩ = ⟨N,(A−I)N⟩ = ⟨N,N⟩ = e²/2,

since AN = 2N. The same identity gives a nonnegative derivative
for smooth mean-zero periodic data entirely on the lowest nonzero
frequency shell, strictly positive when the initial velocity derivative
has a higher-shell component. This conclusion concerns a derivative
at launch. Viscosity still subtracts from total enstrophy growth.
No longer-time regeneration or singularity claim follows.

### Selective locking without prime roots

[SelectiveLock.lean](SelectiveLock.lean) takes any positive real c transcendental
over the rationals and uses free frequencies 1/(c+n). Mathlib's independence
theorem for reciprocal shifts gives rational linear independence of the
whole list. Pair indices 2i and 2i+1. Their free frequency gap is

    dᵢ = 1/((c+2i)(c+2i+1)).

For any N ≥ 0 choose one coupling K halfway between gaps N and N+1.
Under the relative phase law θ′ = dᵢ − K sin θ, pairs 0 through N have
positive speed bounded below by dᵢ − K. Every later pair admits a family
of strictly decreasing trajectories converging to a locked phase.
The initial conditions are parametrised by r > 0 in capture_tail.

The example separates free frequency independence from the dynamics after
coupling. Disjoint pairs allow the scalar laws to coexist. The spectrum
accumulates at zero, so the same coupling dominates ever smaller gaps.
This proves neither collective synchronisation across pairs nor retention
of a record. Any proposed advantage of prime roots needs a stronger test
than coexistence of rational independence and selective pair capture.

### What changes when neighbours share oscillators

[ChainCut.lean](ChainCut.lean) uses the same 1/(c+i) spectrum on a path
with reciprocal edge forces. At a common rotation rate Ω, edge currents
satisfy J(i+1) − J(i) = 1/(c+i) − Ω, J(0) = 0, |J(i)| ≤ K.
This includes sine coupling with strength K. Even the far boundary can
supply a current of magnitude up to K.

Take an integer b ≥ c > 0 and N = b 2^m. Each doubling from b to N
adds at least 1/3 to the frequency sum. The next N sites contribute at
most one. Subtracting the two equal-length sums eliminates Ω and leaves
2J(N) − J(2N), at most 3K. Hence a locked path with at least 2N sites
requires K ≥ m/9 − 1/3. No fixed capacity supports arbitrarily long
locked paths, even allowing Ω to change with length.

This obstruction uses cumulative imbalance across a single edge.
It holds for all positive c, independent of arithmetic. It leaves open
partial synchrony, other network geometries and transient coordination.

### The first correction from the actual equations

For a sufficiently smooth periodic solution from the BrokenPair data,
write P for spatial mean stretching and A = −Δ. Let B(u,v) be the
divergence-free projection of −(u·∇)v. Energy conservation of the
quadratic term and the enstrophy balance give P = ⟨(A−I)u,B(u,u)⟩.
[Exact Fourier arithmetic](test_cell_jet.py) gives the launch derivatives

    P(0) = 0,   P′(0) = e²/2,   P″(0) = −4νe²,
    P‴(0) = (24ν² − 1/3)e².

In particular, the affine extension predicts only −2νe² for P″(0).
It misses half the initial curvature for positive viscosity and e ≠ 0.
At zero viscosity the first correction to linear growth is negative
and cubic in time. Neither sign establishes a later return to zero.

To check the second derivative, set N = B(u,u) at launch. Then
u′ = N − νu, AN = 2N, and B′ = W − 2νN with W = B(N,u)+B(u,N).
Thus u″ = W − 4νN + ν²u. Translation by (π,π,π) fixes N and negates
W, so ⟨W,N⟩ = 0. Differentiating P twice gives −8ν⟨N,N⟩.

The third derivative above is a computer-assisted identity. The test
retains every Fourier mode generated at each order, splitting real and
imaginary parts and projecting with rational arithmetic. The nth velocity
derivative has degrees at most n+1 in e and n in ν by the product rule.
For P through order three the bounds are six and three, so seven distinct
e values and four viscosities suffice by polynomial interpolation.
The PDE identities and the Fourier implementation have not been verified
in Lean. No time integration or assumption of global existence is needed.

### A conditional interval of positive mean stretching

[DriftInterval.lean](DriftInterval.lean) verifies the blind pair at
e = −1 and a sufficient condition for P(t) > 0. Assume t > 0 and
|P(t) − P_aff(t)| ≤ K t². Then it suffices that

    (2ν e² + 2K)t < e².

Here is an analytic way to supply K. On a smooth interval starting at
zero, let M bound the pointwise Frobenius norm of the second time
derivative of the velocity gradient. Let G bound the root mean square
Frobenius norms of both actual and affine gradients. Their difference R
has pointwise norm at most M t²/2 by Taylor's theorem.

Write stretching as the mean of ω(X) · S(Y) ω(Z), evaluated on three
copies of the gradient. Here ω extracts curl and S the symmetric part.
Replace the three arguments one at a time. For a periodic divergence-free
velocity, the root mean square curl equals the root mean square gradient
by integration by parts, and that of S is smaller by a factor √2.
Pointwise, |ω(R)| ≤ √2 |R| and the operator norm of S(R) is at most
√(2/3)|R| since its three eigenvalues sum to zero. Cauchy–Schwarz
therefore bounds each replacement by √(2/3) G² M t²/2. One may take
K = √6 G² M/2. Lean assumes the resulting scalar error inequality.
This estimate presupposes smooth bounds on the interval in question.
