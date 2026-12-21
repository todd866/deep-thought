# How long can an oscillator array take to return?

Measure phase in turns. Each repetition adds a fixed vector to d phases
modulo one. Require every circular error to be strictly below 1/q, for
integer q ≥ 2. The worst first positive return takes **exactly q^d**
repetitions. One repetition count works for all starting configurations.

* [Upper bound](PulseDeadline.lean), circleBound. Divide each circle into
  q half-open arcs. Among q^d + 1 successive observations, two share a
  box. Subtract their indices. Translation preserves circular distance,
  so this difference works from every starting point. This is the
  pigeonhole argument for simultaneous Diophantine approximation.
* [Matching family](PhaseDeadline.lean), lower and exactReturn. Advance
  the phases by 1/q, 1/q², …, 1/q^d turns. The first coordinate forces
  the repetition count to be divisible by q. The second forces the
  quotient to be divisible by q again. Repeat through all d coordinates.
  At q^d the array returns exactly. Allowing equality at the threshold
  would invalidate this lower-bound example.

At q = 10 and d = 6 the first phase returns every ten repetitions.
The full array takes a million. The example is commensurate and uses a
slowest phase with period a million. It demonstrates a worst case and
does not isolate a slowdown caused by dimension alone.

## What the observer gets

For arbitrary isometric pulses on a compact metric space, cover the
space by m open balls of radius ε/4. Encode where an iterate sends
each centre by one covering label. There are at most m^m signatures.
A repeat gives an ε-return uniformly over the space by the triangle
inequality (netBound). The deadline counts applications of the same
pulse word, including the original application.

Every later isometric test keeps the error below ε (allTests). Thus
for a detector with Lipschitz constant L, the separation between two
readings changes by at most 2Lε. A test with that much spare margin
survives the common replay. A discontinuous readout or a test with
arbitrarily little spare margin need not have that guarantee.
The earlier [pairwise result](COMPACT_PULSE.md) allows any continuous
detector and a test chosen for the pair.

Run atlas/check-pulse-deadline.sh and atlas/check-phase-deadline.sh.

## Fast phases, slow collective return

[FastPhase.lean](FastPhase.lean) removes the need for a slow individual
rotation. Fix integer q ≥ 2. Use one reference advancing 1/q turn per
step and d−1 others advancing 1/q + 1/q^j for j = 2 through d.
Every speed is within a factor 1 + 1/q of the reference (band).

For q = 10 and six phases, use 0.1, 0.11, 0.101, 0.1001, 0.10001 and
0.100001 turns per step. With a strict tolerance of 0.1 turn,

* After nine steps the last five have each advanced strictly between
  0.9 and 1 turn. The reference sits exactly on the excluded boundary.
* After ten steps the reference returns exactly. The second phase is
  now exactly on the excluded boundary.
* The first simultaneous return occurs at step 1,000,000.

In general all non-reference phases pass together at q−1 (tailReturn).
The reference returns at q (firstReturn). It forces any simultaneous
match to occur at a multiple of q, when the shared 1/q term vanishes
and the original divisibility argument applies. The joint test succeeds
exactly at multiples of q^d (joint), with exact return at q^d (fullReturn).

This compares two observations of the same dynamics. Adding the reference
to the joint detector changes its first positive match from at most q−1
to q^d. Each oscillator moves quickly, but the smallest relative frequency
is still q^(-d) and the last oscillator has a long exact sampled period.
The example does not establish this delay for generic frequencies.

For a stricter detector of radius 1/(2q), the first joint return remains
q^d under any fixed perturbation smaller than 1/(2q^(d+1)) in maximum
circular distance per step (stable). The allowed error shrinks exponentially.
At q = 10 and d = 6 this sufficient bound is 0.00000005 turn per step.
This stability result concerns the joint detector only.

Run atlas/check-fast-phase.sh for the eight additional theorems.

## Slow collective return with separated frequencies

[SpacedPhase.lean](SpacedPhase.lean) keeps the strict 0.1-turn detector.
For every positive dimension d the constructed speeds lie in [0.10, 0.12]
turns per step. Every pair differs by at least 9/(10000 d). Yet a joint
match occurs exactly at multiples of 10^d (jointSpaced, speedBand,
separation). The gap is of order 1/d, the best possible order in a
fixed interval by sorting the speeds and summing consecutive gaps.

For six phases the speeds are 0.1, 0.11, 0.101, 0.1131, 0.11401 and
0.115001. The smallest gap is 0.00091. The first joint match occurs
at step 1,000,000. The nine-step tail guarantee above belongs to the
earlier construction.

Take k = floor(log₁₀ d) + 3. Keep the first k speeds of the fast family
(or all of them when d ≤ k). To each remaining speed at zero-based index
i add 0.01 + i/10^k. The first k readings force any candidate match to
occur at a multiple of 10^k. At those steps every added offset contributes
an integer number of turns, so the entire match schedule survives.

### What pairwise gaps miss

For three successive shifted speeds starting at i ≥ k, subtracting
neighbouring gaps cancels the linear spacing exactly (secondDifference).

    (f[i+2] − f[i+1]) − (f[i+1] − f[i]) = 81 / 10^(i+3).

For the last three shifted speeds this is 81/10^d. In the six-phase
example the two gaps are 0.000991 and 0.00091, differing by 0.000081.
Thus an exponentially slow combination remains accessible to a detector
using three phases. This is a linear combination of frequencies. It
requires no physical coupling or statistical dependence. The construction
still uses exponentially fine frequency specification.

Run atlas/check-spaced-phase.sh for all nine theorems.

## Removing the three-phase residual

[PhaseTriples.lean](PhaseTriples.lean) gives a different array for each
positive dimension d. It retains speeds in [0.10, 0.12] and the first
strict 0.1-turn match at 10^d. At the same time every pairwise gap and
every absolute value |x+y−2z| for distinct entries is at least

    1 / (2000 (2d² + 1)).

The formal statement gives half a mesh step. The displayed bound follows
from grid with 2d² ordered tests. All three choices of z are covered.
This removes the specific slow combination from the previous construction.
It does not exclude other integer relations or imply statistical independence.

[PhaseAvoidance.lean](PhaseAvoidance.lean) gives the more general mechanism.
Choose M predictions for each new frequency. They can depend on every
earlier frequency. Keep the first k = floor(log₁₀(M+1)) + 3 entries of
the fast family. Each subsequent speed has M+1 candidates spaced 10^(-k)
apart. Each prediction excludes at most one candidate within strictly
half a mesh step. Whichever remaining candidate we choose, the first k
entries force the new offsets to cancel at all possible joint matches.
The guarantee against arbitrary predictions applies only after the prefix.

For the triple result use predictions 2x−y and (x+y)/2 for earlier x,y.
Allowing x=y covers pairs. The prefix itself satisfies these bounds by
the spacing of its decimal digits. If d ≤ k the prefix is the whole array.

[Exact examples](phase_triples.py) use integer arithmetic. At d=6 one
solution is 0.100000, 0.110000, 0.101000, 0.100100, 0.100310, 0.100401.
Its minimum gap is 0.000091 and minimum triple residual is 0.000110.
Exhaustive checking gives the first joint hit at step 1,000,000.
For d=12 and 30 the script checks the digit structure and all pairs and
triples without enumerating the orbit. Frequency precision still grows
with d. This construction makes no claim about generic oscillator arrays.

Run atlas/check-phase-avoidance.sh, atlas/check-phase-triples.sh and
python3 -B atlas/phase_triples.py.
