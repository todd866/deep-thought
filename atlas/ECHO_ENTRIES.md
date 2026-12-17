# How often does a close return reveal motion?

The [random-sign calculation](ECHO_SIGNS.md) counts possible targets.
Here the residuals come from one deterministic schedule of elapsed
intervals, with no random choice of signs. Take m ≥ 2 distinct primes,
ω_j = log p_j, v = ‖ω‖₂ and d(t) the principal angular residues of ωt.
A return is a visit to the open ball ‖d(t)‖₂ < R, with 0 < R < π.

Count an inward crossing once, omitting tangencies. Write V_m for the
volume of the unit Euclidean m-ball. The long-run quantities are

    fraction of elapsed time inside = V_m R^m / (2π)^m
    entries per unit elapsed time   = v V_(m−1) R^(m−1) / (2π)^m
    mean duration per visit         = R V_m / (v V_(m−1)).

For log 2, log 3, log 5 and R = 0.1 radians the mean entry spacing is
about 3817.55 model time units and the mean visit lasts 0.06447.
These are long-run averages. No independence of successive visits,
exponential waiting law or finite-time convergence rate is assumed.

## From occupancy to crossings

The time average of each nonconstant Fourier mode tends to zero by
integration, since unique factorisation rules out a zero integer
combination of the rates. Trigonometric polynomials approximate continuous
functions uniformly on the torus. Approximating indicators from above
and below gives volume fractions for regions with boundary of volume zero.

In the lifted Euclidean orbit, parallel lines in direction e = ω/v
enter the ball at b − e√(R²−‖b‖²), where b ranges over the open radius-R
disk perpendicular to e. Sweep these points forward by length ℓ < π−R.
The resulting set lies inside the fundamental cube and has volume
ℓ V_(m−1) R^(m−1) by slicing along e. Its boundary has zero volume.
Each transverse crossing accounts for exactly ℓ/v time in this set,
even for a shorter visit to the ball. There is only a bounded endpoint
error. The same argument on subdisks or regular patches makes b uniform
in the disk under entry counting. This proves the rate. Dividing
occupancy by rate gives mean duration.

## Typical entries still reveal motion

Fix one preparation law for each m before selecting an interval.
Require pairwise independent uniform control phases and independent
uniform X as in the sign calculation. Each trial compares a replay
and an advance from the same prepared start, with the candidate interval
the same under both hypotheses. The schedule is determined from the
rates alone. It supplies no observation of which hypothesis occurred.

First let elapsed sampling time tend to infinity at fixed m,R. Then
let m grow and R tend to zero, with independent Gaussian sensor errors
of standard deviation R at both readings. In both sampling schemes below,
the optimal full-reading success tends in probability to **53.8447%**.
The repeated binary sensor with B = floor(0.9/R) reaches **52.3629%**.

* **Random instant conditioned on being inside.** The limiting point
  is uniform in the ball. Its direction U is uniform on the sphere and
  its radius divided by R tends to one since P(radius ≤ aR) = a^m
  for 0 < a < 1. The direction has independent fair signs given the
  magnitudes, and max |U_j| tends to zero in probability. Indeed
  E Σ U_j⁴ = 3/(m+2). Thus the sign result applies. Normalising by R
  instead of the actual radius multiplies the linearised drift by a
  factor tending to one, harmless by its bounded second moment. The
  Taylor remainder divided by R is at most 7R/4.
* **One sample at each entry.** The radius is exactly R. The direction
  has density proportional to max(0,−e·U) relative to sphere area,
  by the projected disk area formula. Its signs need not be independent.
  The bound below transfers convergence from uniform directions.

For clarity, rotational symmetry gives E U₁² = 1/m. Expanding the fourth
moment of (U₁+U₂)/√2 gives E U₁⁴ = 3 E U₁²U₂². Expanding (Σ U_j²)²
then gives the fourth moment above. Put Z = √m e·U, so E Z² = 1 and
E Z⁴ ≤ 3. The polynomial bound 16|Z| ≥ 12Z²−Z⁴ gives E|Z| ≥ 9/16.
Thus W = max(0,−Z) has mean at least 9/32 and second moment 1/2.
For any exceptional set of sphere probability p, Cauchy–Schwarz gives

    entry probability ≤ √(p/2) / (9/32) ≤ √(7p).

Consequently even selecting every crossing once cannot preserve a
positive fraction of exceptional directions as their area vanishes.
At each fixed dimension the success functions are continuous in the
proposed residuals by Gaussian smoothing. Time averages of their bounded
continuous transforms therefore follow the stated spatial laws. This
avoids any assumption on the boundary of a decision-level set.

## Moving the reading within a visit

The rate calculation also bounds how much a schedule can gain by
selecting the closest approach, exit or any point within each visit.
Use the same test noise R and choose the point from orbit geometry
alone. For uniform impact point b in the perpendicular disk, the chord
length L obeys

    E_entry L² = 4(R²−E‖b‖²) = 8R²/(m+1),

since P(‖b‖ ≤ aR) = a^(m−1). For two intervals in the same visit the
drift difference has mean zero and second moment at most 3L². This
uses pair independence and the Lipschitz estimate on each increment
difference. Convolving with N(0,2R²) bounds total variation by
E|D₁−D₂|/(2√π R), by integrating the absolute Gaussian derivative.
Wrapping can only decrease this distance. With replay unchanged,
optimal success and the success of any one fixed rule each change by
at most half this bound. Averaged over entries the change is at most

    √(3/(2π(m+1))).

This estimate holds even for the largest difference in success across
a given chord since its bound uses only L. In particular the same
limiting accuracies hold at closest approach, where directions live
in a hyperplane and the sphere density argument alone cannot apply.
The flux estimate above transfers vanishing exceptional probabilities
for arbitrary directional sets. It does not make the two direction
laws equal or imply independence across visits.

## Scope and checks

The schedule samples alternative intervals from the prepared start.
It does not establish a success frequency for one known trajectory of
the hidden phases. The limits are ordered. For a finite experiment,
rare visits can dominate feasibility. This model presupposes time.

[Lean](PhaseEcho.lean) checks the polynomial minorant, its finite weighted
moment implication and the flux transfer inequality. The torus and
statistical arguments are analytical. [Tests](test_echo_entries.py)
intersect a lifted log 5, log 2 orbit with lattice disks over 100,000
turns of the faster oscillator at R = 0.4. Excluding endpoint visits
gives 13,863 entries versus 13,863.014 from the asymptotic rate times
the window, and mean duration 0.358525 versus 0.358557.

[Intrinsic registration](ECHO_GATE.md) compares pulse counts with inner
entries without specifying traversal speed.
