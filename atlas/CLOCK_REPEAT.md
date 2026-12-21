# Repeated changes of a dephased reading

A clock can return to its initial reading after a million cycles. The
[endpoint bound](MASTER_FLOW.md) then gives zero on the left. Count
movement instead. Keep the same finite Hermitian evolution, fixed diagonal
reading q, integrability and gap g > 0 on every driven transition changing
q. Write B for the expected reading, P for purity and E for the cumulative
squared drive weighted by the reading differences as in MasterFlow.

## Verified bounds

[ClockRepeat.lean](ClockRepeat.lean) proves for every finite partition

    g (Σ |B(tᵢ₊₁) − B(tᵢ)|)² ≤ E(T) [P(0) − P(T)].

The proof integrates the absolute current using both signs of the
instantaneous estimate. It handles zero drive. A tick means an expected
reading change of magnitude at least δ > 0. It need not be a full cycle.
A single noisy measurement need not distinguish these expectations.

For n resolved ticks and E(T) ≤ W T, W > 0, loss of at most one unit of
purity implies T ≥ g δ² n² / W. There is a stronger restriction on a
single infinite run. Write Tₙ for the nth tick time and Pₙ for its purity.
Applying the partition result from tick m to tick n and bounding the
window budget by the cumulative budget gives

    (g δ² / W) (n − m)² ≤ Tₙ (Pₘ − Pₙ).

The Lean theorem superquadratic takes this window inequality, nonnegative
purity and nonnegative times as inputs. It proves Tₙ/n² tends to infinity.
Choose a starting tick with purity arbitrarily close to the infimum.
Beyond twice that index, at least half the ticks must fit inside the
remaining arbitrarily small purity reserve.

For actual positive costs Eₖ between successive ticks, reciprocal_budget
also proves Σ g δ²/Eₖ ≤ P₀ − Pₙ from the individual step inequalities.
The window argument uses time translation of the master equation and
additivity of the budget on paper. No purity replenishment is allowed.

## How close can a driven system get?

Consider the family of deadlines Tₙ = O(n² log(n+1)^p), p ≥ 0.
Under a cumulative drive cap E(t) ≤ W t, **p > 1 is necessary and
sufficient for existence** in this model class, for some fixed positive
contrast. Lean checks the necessary exponent from the window
inequality and the dyadic deadline T(2ʲ⁺¹) ≤ C 4ʲ (j+1)ᵖ for every j ≥ 0.
The asymptotic deadline implies this after increasing C to cover the
finite initial segment. This comparison and the construction are on paper.

* Necessity. Use the window inequality on disjoint blocks from tick
  2ʲ to 2ʲ⁺¹. Each block consumes at least a fixed positive constant
  times (j+1)⁻ᵖ purity. For p ≤ 1 this sum diverges.
* Sufficiency. Take a qubit initially at +Z, q = Z, H = u X and constant
  off-diagonal dephasing g. In Bloch coordinates y = −r sin θ, z = r cos θ,
  the equations y' = −2uz − gy, z' = 2uy give

      r' = −g r sin² θ,    2u = θ' + g sin θ cos θ.

  At a pole, turn off the drive and wait without losing purity. During
  pulse k ≥ 1 of width wₖ = a / (k log(k+1)^p), a > 0, advance θ from
  (k−1)π by π(3s²−2s³), with s the fraction of the pulse elapsed.
  The drive joins continuously to zero. Total pulse time is finite
  when p > 1. Hence r ≥ exp(−g Σ wₖ) > 0 and consecutive pole readings
  differ by at least twice that lower bound.

  The pulse cost is ∫4u² dt. The cross term integrates to zero at the
  poles, so it lies between 6π²/(5wₖ) and
  Uₖ = 6π²/(5wₖ) + g²wₖ/4. Wait Uₖ/W **before** each pulse. This
  ensures the cumulative cap even mid-pulse. Total time through n pulses
  is Σ(wₖ + Uₖ/W) = O(n² log(n+1)^p).

The schedule uses an external controller with unbounded peak amplitude
and increasingly long waits. It cannot explain the origin of an autonomous
clock. A uniform instantaneous drive cap is a stronger constraint.
With g = 0 a constant X drive oscillates indefinitely at fixed contrast.
Protected phase readings, extra dissipators or refreshed registers can
also fall outside the hypotheses. E is not thermodynamic work.

Run atlas/check-clock-repeat.sh for the nine audited theorems.
Run python3 -B -m unittest atlas.test_clock_repeat atlas.test_pole_schedule
for the damped oscillator, zero-gap control and direct Bloch integration
through 32 pulses at p = 1.1, 1.5 and 2. These finite numerical checks
cannot establish asymptotic scaling.

For a fixed transverse peak, [PeakClock](PEAK_CLOCK.md) proves a finite
tick bound for a single dephased qubit, independent of elapsed time.
