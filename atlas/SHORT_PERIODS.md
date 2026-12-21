# Exponential collective recurrence from short individual periods

Take a reference advancing 1/10 turn per step. For each selected prime
p > 10 add floor(log₃ p) oscillators, with speeds

    1/10 + 3ʲ/p,    j = 0, …, floor(log₃ p) − 1.

All speeds lie between 0.1 and 0.1 + 1/3 turns per step. Count the
reference in the total D. Observe the phases at integer steps. A match
means every phase is strictly less than 0.1 turn from its own start.

[ShortPeriods.lean](ShortPeriods.lean) proves that the first positive
match occurs at exactly 10 times the product of the selected primes.
That number is at least 3ᴰ. Each oscillator in group p returns exactly
after 10p steps. The reference returns every ten steps.

## Why approximate agreement forces an exact return

The reference rules out steps that are not multiples of ten, so the
common 1/10 term disappears. Within one group the first error is the
circular distance of n/p from zero. Each successive mode triples it
without wrapping whenever the previous error is below 0.1. If p does
not divide n, the first error is at least 1/p. After k−1 triplings,
where k = floor(log₃ p), the error would be at least 3^(k−1)/p > 1/9.
This rules out a match. The prime factors combine by coprimality.

## Local observations and precision

[PeriodBudget.lean](PeriodBudget.lean) takes all primes above ten up
to m² for integers m ≥ 2. A prime counting bound gives m ≤ 4(D+10).
Consequently each local period is at most 160(D+10)². Every rate can
be specified by a numerator and denominator using O(log D) bits each.
Any r selected modes and the reference return exactly within
10 [160(D+10)²]^r steps, polynomial in D for fixed r.

This removes the long individual sampled periods of the earlier
[decimal construction](PULSE_DEADLINE.md). It assumes exact rational
updates and a shared sampling step. Long-term stability under drifting
frequencies is a separate question. The oscillators do not interact.
The delay arises from requiring simultaneous agreement. A few exact
readings plus knowledge of the model may still predict the full period.

## Checks

Run atlas/check-short-periods.sh and atlas/check-period-budget.sh for
the Lean and axiom checks. Run python3 -B atlas/short_periods.py for
independent integer checks of every residue in each group and the
least common multiple of the individual periods. Example cutoffs
need not be squares, since the schedule holds for any finite set of
primes above ten.

| Largest prime | D | Longest individual period | First collective match |
|---:|---:|---:|---:|
| 23 | 11 | 230 | 10,623,470 |
| 47 | 29 | 470 | 29,280,465,837,547,210 |
| 97 | 62 | 970 | 109,788,950,664,072,305,940,623,911,777,702,670 |
| 997 | 788 | 9,970 | 414 digits |

## What survives measurement error and drift?

[TickNoise.lean](TickNoise.lean) separates three kinds of uncertainty.
Write P for the product of the primes and T = 10P. Read phases in turns,
with a known initial configuration subtracted and channels labelled.

**One noisy observation.** For the ideal rates every tick from 0 to
T−1 is uniquely identifiable if every phase error is strictly below
1/20 turn. A shared reading for two ticks would put every corresponding
pair less than 1/10 turn apart. Applying the schedule theorem to their
difference rules this out. This is uniqueness given a compatible
observation, with no bound on the computation required to find the tick.

The threshold is sharp. Take the unique tick n in this range divisible
by P and congruent to 1 modulo 10. Every channel then reads 1/10.
The constant reading 1/20 is compatible with both zero and n at the
closed error bound 1/20 (commonShift, midpoint).

**Persistent speed errors.** With the return detector tightened to a
strict 1/20 turn, errors below 1/(20T) turn per step preserve the first
return at T (safeDrift). Conversely, decreasing every rate by 1/(10n)
turn per step makes tick n an exact return. Since n ≥ P, this change
is at most 1/T (drift). Specifying the ideal rational rates is cheap.
Maintaining the full absolute schedule under arbitrary constant rate
errors requires accuracy on the inverse-period scale.

**Relative phase.** Subtract the reference reading from each other
reading. The strict 1/10-turn test now succeeds exactly at multiples
of P. Any common additive phase shift cancels, even if different at
each observation (relativeSchedule, offsetInvariant). This discards
a factor of ten in period and retains exponential growth. It does
not protect against differential drift, changes in sampling interval
or arbitrary independent channel noise.

Run atlas/check-tick-noise.sh for these seven results.

## Local repair of independent errors

[LocalPhaseRepair.lean](LocalPhaseRepair.lean) uses the relative phases
directly. A group for p has p valid patterns. Pattern a has jth coordinate
a·3ʲ/p modulo one. Distinct patterns are separated by at least 0.1 turn
in maximum circular distance. The controller recognises a pattern within
strictly 0.05 turn and writes the next ideal pattern. It only needs the
local reading and the group's fixed codebook. The formal decoder uses
classical real comparisons. Its default for unmatched readings lies
outside the guarantee.

At every step allow arbitrary independent perturbations of this write.
If the initial reading and each new reading differ from their intended
patterns by strictly less than 0.05 turn per coordinate, the decoded
index tracks the local residue indefinitely. The error may change at
every step. With aligned starts, simultaneous decoded zero occurs exactly
at multiples of the prime product, at least 3^D for D relative modes.
The measured phases themselves need never return exactly.

The budget can be split into a physical error strictly below 0.025 turn
and a measurement error at most 0.025 turn (splitBudget). Rounding to
the nearest of 20 equally spaced bins satisfies the latter requirement.
[Integer test](local_phase_repair.py) checks all 2,099 reachable local
pattern and quantised reading pairs on a 40p-unit grid for primes 11
through 47. These 11 groups have 28 relative modes and a joint decoded
period of 2,928,046,583,754,721 steps. The test checks the local transitions.
The Lean induction supplies the guarantee across time.

This controller actively resets each group every step. It assumes a
shared update event, adequate actuation and stable local templates.
It does not derive spontaneous locking or a clock from timeless dynamics.
The reset is many-to-one (collapses). Retaining the exact difference
between the reading and its recognised pattern makes the controller input
recoverable from the output and that difference (restore, lossless).
This is an injective description of one update. It does not reverse
sensor quantisation or external noise, bound memory use over time, or
establish a thermodynamic cost.

Run atlas/check-local-phase-repair.sh and python3 -B atlas/local_phase_repair.py.

## Smooth correction without a decoder in the loop

[SineClock.lean](SineClock.lean) replaces each group by a single rotor.
Use a real coordinate x wrapped at 2πp. One full physical turn has p
sectors of width 2π in this coordinate. Use the same update at every step,

    F(x) = x + 2π − sin(x)/2.

In physical turns θ this reads θ ↦ θ + 1/p − sin(2πpθ)/(4πp).
The sine term is a built-in restoring force in the discrete map.
The controller never reads the tick or chooses a stored pattern.

The lifted map is bijective and commutes with addition of a full turn.
Its lower slope bound is 1/2. Within half a radian of a sector centre,
the magnitude of the error after the ideal update is at most 3/4 of its
previous value. A disturbance of at most 1/8 radian after each step
therefore keeps the rotor inside that neighbourhood indefinitely from
an aligned start. A wrapped detector with up to 2 radians of additional
error identifies the home sector exactly at multiples of p. The joint
home schedule is the product of the selected primes.

[HarmonicRead.lean](HarmonicRead.lean) connects the rotor to the previous
codebook. Observe harmonics 1, 3, 9, … through 3^(floor(log₃ p)−1).
The rotor error contributes less than 0.03 turn at each harmonic.
With up to 0.02 turn of additional error per harmonic the passive
decoder recovers the correct residue at every step. The 11 primes
from 11 to 47 therefore need 11 rotor coordinates and 28 harmonic
readings. The 28 readings are functions of those coordinates.

The physical disturbance allowance is 1/(16πp) turn per update.
The constant sensor margin assumes direct access to the harmonics.
Adding noise to a single phase before multiplying it can amplify that
noise. Invertibility concerns the ideal map, without unknown disturbances.
The model prescribes the periodic force, initial neighbourhood and shared
update step. It does not derive them or show spontaneous entrainment.

Run atlas/check-sine-clock.sh and atlas/check-harmonic-read.sh for the
12 proofs. The [wrapped simulation](sine_clock.py) checks 26,000 local
readings with perturbations at the stated limits. The three-rotor test
covers two full returns. The larger case tests a short prefix only.

## A continuous reference and a programmable event

[PhaseCrossing.lean](PhaseCrossing.lean) replaces the discrete update
with a continuous relation. Let u be the unwrapped angle of a reference.
A rotor of circumference 2πp has lifted position

    x(u) = u + 2πb + 2 arctan(c exp(−u)).
    dx/du = 1 − sin(x − u).

The integer b selects a sector. Any initial displacement strictly
between −π and π from its centre is allowed, by taking c equal to
the tangent of half the displacement. The displacement stays inside
that sector relative to u and tends to zero as u increases. Different
initial sectors remain distinguishable in the full rotor even as the
local phase mismatch decays. Sector boundaries are excluded.

At reference crossings u = 2πn, the rotor lies in its home sector
exactly when p divides n+b. For distinct primes every assignment of
starting sectors selects one joint home crossing per product cycle.
To select crossing a, set b = p − (a mod p) on each rotor. With p equal
to 11, 13 and 17, the starting sectors 2, 10 and 9 select 42, 2473,
4904 and so on. Small initial displacements within those sectors leave
this schedule unchanged. A numerical check over 5000 crossings with
c equal to 2, −3 and 12 reproduced those three hits.

The chain rule gives the corresponding evolution along any differentiable
reference trajectory. Every continuous strictly increasing unbounded
reference starting at zero reaches each crossing exactly once. The
crossing indices are independent of its speed. Elapsed times between
events can vary. The observer samples at reference crossings, so the
claim concerns coincidence there, not every instant of overlap.

The model prescribes a common reference and its coupling to each rotor.
It does not derive the reference, a direction of change, or physical
time. The sector choices store a modular schedule, not a general-purpose
program. The disturbance bounds of the discrete map are separate.

Run atlas/check-phase-crossing.sh for the ten theorems.

## A reference generated by the rotors

[PeerClock.lean](PeerClock.lean) replaces the prescribed reference with
an autonomous all-to-all interaction. Each rotor has circumference 2πp
and sends only angular differences wrapped into [−π,π). With unit
coupling gain the law is

    dxᵢ/dt = wᵢ + meanⱼ wrap(xⱼ − xᵢ).

The frequencies w can differ. Choose lifted starting deviations v and
frequencies w each with spread strictly below π, and positive mean
frequency W. Write V for the mean of v. For any sector labels bᵢ the
following path solves that law for t ≥ 0.

    eᵢ(t) = (wᵢ−W) + exp(−t) [(vᵢ−V) − (wᵢ−W)]
    xᵢ(t) = Wt + 2πbᵢ + eᵢ(t).

The differences of e remain inside the wrapping interval by convexity.
Their mean is zero, so each feedback term equals −eᵢ. Adding that
term to the position gives the same phase Wt modulo 2π at every rotor,
even during the transient. The rotors approach common speed with
generally unequal phase offsets. The reference signal is computed
from the state. Its zero crossings occur at t = 2πn/W.

### What an observer misses

Choose distinct prime sector counts p. To register at crossing k modulo
their product, set each b to p − (k mod p). The home detector reads
the full 2πp circle. Every pairwise coupling signal discards the sector
by wrapping at 2π. Consequently two different schedules can have
identical coupling histories at all nonnegative times, including
the same reconstructed clock phase, and disagree on the home event.
The theorem splitRecord proves this directly. Even a complete noiseless
history through this particular observation channel fails to identify
the schedule. Observing sector labels would distinguish the states.

[Direct numerical integration](peer_clock.py) uses the differential
equation without inserting the analytic trajectory. With 11, 13 and 17
sectors, frequencies 0.8, 1.05 and 1.15, the two runs registered at
42 and 2473 versus 43 and 2474 over 2500 revolutions. Across 30,000
sample points the largest difference in messages was below 1.4e−12
radians. The proof supplies exact equality for the constructed paths.

This model still uses a continuous evolution parameter and a chosen
phase origin. The spread conditions, complete coupling and initial
sector labels are assumptions. It verifies a family of solutions and
does not establish global attraction, spontaneous sector selection,
or emergence of physical time.

Run atlas/check-peer-clock.sh and python3 -B atlas/peer_clock.py.

## How much memory is hidden, and how long does it take to read?

[PeerFibres.lean](PeerFibres.lean) fixes the deviations, frequencies
and clock origin. Only the programmed slot varies over one cycle. Let
P be the product of all sector counts and Q the product for a selected
subset of rotors, with empty product one. Give an observer the complete
history of every pairwise coupling message, plus the exact lifted
trajectories of the selected rotors. Exclude the joint event for now.

Two histories agree exactly when their programmed slots agree modulo Q.
Thus every possible history admits exactly P/Q schedules. The explicit
bijection numbers them by taking the common remainder and adding successive
multiples of Q. This statement concerns the specified family and sensors.

Two ways of distinguishing the remaining schedules have very different costs.

* A fixed-length label of b bits suffices exactly when 2^b ≥ P/Q.
  The encoder must have access to the hidden distinction. No processing
  of the identical histories alone supplies this label.
* If the only additional observations are joint event bits at consecutive
  crossings starting at zero, the sharp worst-case prefix length is P−Q.
  Each positive bit identifies the slot. After P−Q observations, the
  remaining Q slots all have different remainders modulo Q. With one
  fewer observation when Q < P, slots P−Q−1 and P−1 remain indistinguishable.

| Sector counts | Read directly | Candidates | Minimum bits | Worst-case crossings observed |
|---|---|---:|---:|---:|
| 11, 13, 17 | None | 2,431 | 12 | 2,430 |
| 11, 13, 17 | 11, 13 | 17 | 5 | 2,288 |
| Primes 11 through 47 | None | 2,928,046,583,754,721 | 52 | 2,928,046,583,754,720 |
| Primes 11 through 47 | All except 47 | 47 | 6 | 2,865,747,720,270,578 |

The waiting bound counts consecutive crossings, including those whose
outcome is already predictable. An observer can skip reading such bits
but still has to wait for the relevant crossings. The model does not
grant the observer a way to accelerate or perturb the clock.

Run atlas/check-peer-fibres.sh for the six results and the explicit bijection.

## Measuring a hidden schedule by adjusting the known channels

[PeerProbe.lean](PeerProbe.lean) changes the observer's access. The
observer still receives only a joint event bit at each crossing in
addition to the original history, but can offset the known channels
before the detector combines them. The hidden channels and the motion
itself are untouched. Access to the detector inputs is essential.
A recorded stream of joint bits cannot be adjusted retrospectively.

Write R = P/Q for the product of the hidden sector counts. At crossing n
subtract the known sector label from each visible channel and add the
label that would make it register at n. In sector units the shift is

    (k mod p) − (n mod p),

where k is any schedule consistent with the known history. All candidates
give the same shift (readoutShift). All known channels now pass the test.
The joint bit answers exactly whether the hidden schedule equals n modulo R.

Every known-history class contains each hidden residue exactly once.
At crossings 0 through R−2 the observer can test all but one possibility
and infer the last by exclusion. This is optimal. Before the final test,
the last two residues both give only negative answers for every possible
setting of the known channels, even with adaptive choices. No choice can
make an absent hidden coincidence occur.

| Observation | Worst-case crossings, first 10 of 11 rotors known |
|---|---:|
| Fixed joint detector | 2,865,747,720,270,578 |
| Adjustable known inputs | 46 |

The gain factor is exactly Q when R > 1. It comes from changing which
coincidences the detector accepts. It does not accelerate the actual
collective return. An unrestricted six-bit label would require a different
source with direct access to the hidden distinction.

Run atlas/check-peer-probe.sh and python3 -B atlas/peer_probe.py.
The integer tests enumerate every candidate in three history classes
with 17, 221 and 47 possible schedules respectively.

## When the event detector makes mistakes

[PeerErrors.lean](PeerErrors.lean) allows up to e arbitrary bit flips in
a known-length record, including missed coincidences and false positives.
Crossings still start at zero and their indices are known. For R ≥ 2
hidden candidates the sharp worst-case observation length is

    L = (e+1)R − 1.

Aligning the known inputs gives one positive per hidden cycle. At this
length every residue except the last has appeared e+1 times, and the
last has appeared e times. Any two possible ideal records differ in
at least 2e+1 positions. No corrupted record can be within e flips of
both. The true schedule is the unique compatible candidate.

At any shorter length the last two residues have each appeared at
most e times. Suppressing those positives makes both records entirely
negative. The same pair defeats every choice of known-channel settings,
including the settings an adaptive controller would choose after an
unbroken sequence of negative answers. This lower bound uses only missed
events. It does not assume access to hidden channels or a way to change
the crossing order.

For R = 47 the deadlines are 46, 93 and 140 crossings for zero, one
and two flips. More generally, if the adversary may flip floor((L+1)/R)
bits at every proposed horizon L, no finite horizon guarantees recovery.
This is a worst-case corruption model. It gives no failure probability
for independent sensor noise, and it assumes the crossings themselves
are counted correctly.

Run atlas/check-peer-errors.sh and python3 -B atlas/peer_errors.py.
The [integer decoder](peer_errors.py) checks all allowed flip patterns
in four small cases, including all 4,418 one-or-zero-flip records for
47 candidates. The four cases total 26,768 checks.
