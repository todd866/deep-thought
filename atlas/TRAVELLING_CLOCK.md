# How long can a travelling wave hide its half-step?

A binary pattern slides left by one site per frame. A detector reads w
adjacent sites for t consecutive frames, starting at frame zero. Consider
two candidate streams, one with period p and one with period p+1, for odd
p > 1. Periods need not be minimal. A half-step is a single map of the
stream's shift orbit to itself whose square advances one frame.

[TravellingClock.threshold](TravellingClock.lean) gives the sharp bound.
For positive widths and durations, matching movies force the same
half-step answer for every such pair exactly when

    w + t − 1 ≥ 2p.

This is a pairwise guarantee under the period promise. Within either
single period class the same length also suffices, since it covers a
whole period. There is no universal finite duration at fixed width if
the candidate periods can grow without bound.

## Why the bound is tight

For p = 15 the first 29 samples can be fourteen zeros, a one, and
fourteen zeros. Repeat the pulse every 15 or every 16 sites. Sample 30
is a one only for the first stream. Both move freely through the sensor.
Eight shifts twice advances the first stream by one position modulo 15.
On the second, no integer m satisfies 2m = 1 modulo 16.

Why consider only translations? Any square root commutes with its square.
Once it chooses the image of the initial stream, that fixes its action on
every shift. This is the criterion lemma. The orbit is finite and discrete
for periodic streams, so every orbit map is continuous in the usual
product topology. Lean proves the algebraic statement directly. Its
streams are one-sided and periodic, so the shift on each orbit is
invertible even though the unrestricted one-sided shift is not.

The upper bound is the consecutive-period case of the classical
[Fine–Wilf theorem, Theorem 4.1](https://www.numdam.org/item/10.1051/ita%3A2008025.pdf#page=5).
A common block of length 2p has period one. Lean proves this case
directly and shows that the two full streams coincide. The application
here is that the extremal ambiguity survives even for the single yes/no
question about a half-step. Overlapping frames cover w+t−1 distinct sites.

## Scope

The [shielded wave](EDGE_WAVE.md) admits permanent ambiguity. This is
a different model with free transport and a sharp finite delay. It does
not settle what happens when a wall in the original wave leaks, or
identify physical elapsed time with sample count.

Run `atlas/check-travelling-clock.sh` using the pinned Lean toolchain.

## Optimal sampling can deliberately discard the waveform

[ClockArray.lean](ClockArray.lean) allows a different instrument. Suppose
one stream is known to have period p or q = p+1, with p odd. Read the q
sites 0, p, 2p, …, p² simultaneously. For p = 15 this takes 16 readings
spanning 226 sites, compared with 30 consecutive readings. The saving
in sample count costs spatial reach.

* For period p every sensor reads the same phase. All these inputs
  admit a half-step, since advancing (p+1)/2 twice works.
* For period q the sensors visit every phase in reverse order. Restore
  the order and test the half-step criterion on the resulting block.
  A constant block also gives the correct answer for all period-p inputs.
  Testing constancy alone would fail for a repeating 001 block at q = 6.

The array preserves the answer even though it can map 2^(p−1) different
p-bit blocks to the same all-zero record. A task can require far fewer
distinctions than reconstructing every possible input would suggest.

No deterministic adaptive point-query tree can guarantee fewer readings.
On the blank input it must visit every residue modulo q. Otherwise a
single pulse in the missed residue produces exactly the same answers
along that branch, yet has no half-step. This counts individual binary
site readings, excluding aggregate queries and probabilistic errors.

Lean verifies the fixed array's sufficiency and the adaptive lower bound.
The executable decoder is separately checked against all 131,064 binary
words of lengths 3 through 16. Run `atlas/check-clock-array.sh` and
`python3 -B atlas/check_clock_array.py`.

## The spatial cost of minimising sample count

At the minimum count q, the array's required width depends sharply on
the factorisation of q. Write q = p+1 = d·2^k with d odd and p odd.
For a fixed one-frame array of q point sensors the smallest possible
width, counting both endpoints, is exactly

    W = (q − d)p + d.

| Candidate periods | Fixed sensors | Minimum width | One optimal layout |
| --- | ---: | ---: | --- |
| 13 and 14 | 14 | 98 | Two blocks of seven, starts 0 and 91 |
| 15 and 16 | 16 | 226 | Every fifteenth site from 0 to 225 |
| 17 and 18 | 18 | 162 | Two blocks of nine, starts 0 and 153 |
| 19 and 20 | 20 | 290 | Four blocks of five, starts 0, 95, 190, 285 |

Thus the next larger pair of periods can require a smaller instrument.
For 15/16, 30 adjacent sensors fit in 30 sites. Reducing their number
to 16 requires at least 226 sites. The width theorem applies to fixed
layouts at minimum count. The adaptive lower bound above concerns the
number of queries only.

### Why the odd part determines the geometry

The blank record forces coverage of all q residues. With exactly q sites,
index each by its residue r modulo q and call its location f(r).
[ClockGeometry.lean](ClockGeometry.lean) verifies four results.

1. **oddPart**. A q-periodic stream has a half-step precisely when it is
   d-periodic. If the shift equals two identical phase advances, a period
   2n gives a period n by iterating the equality n times. Strip every
   factor of two. Conversely any odd period supplies a half-step.
2. **classification**. A layout works exactly when residues equal modulo
   d have locations equal modulo p. Otherwise a pulse on one p-phase
   mimics a q-word that violates d-periodicity. Conversely a p-stream
   always produces a d-periodic reconstruction, and a q-stream is
   reconstructed exactly.
3. **reach**. Each of the d groups needs q/d distinct sites spaced by
   multiples of pd, since p and d are coprime. Even the latest group
   to start needs that much room. Its first site is at least d−1
   positions from the left edge.
4. **attain**. Put d adjacent sensors at each start jpd for j from zero
   through q/d−1. These blocks cover every phase and attain W.

This is a sampling theorem under an exact two-period promise. The
arithmetic effect concerns the geometry of an observer, with no
assumption about what generates the wave or selects physical dimensions.

Run `atlas/check-clock-geometry.sh` for the proofs and
`python3 -B atlas/check_clock_geometry.py` to compare the rule against
all layouts modulo pq for q = 4 and 6 and check the construction for
even q through 512.

## Feedback removes the quadratic spatial cost for powers of two

Take p > 1 and q = p+1 a power of two. The observer has random access
to a frozen snapshot. A query reads one site and the next query may
depend on the answer. The observer does not pay for travel or switching.

| Periods 15 and 16 | Worst-case readings | Width in sites |
| --- | ---: | ---: |
| Consecutive fixed probes | 30 | 30 |
| Minimum-count fixed array | 16 | 226 |
| Adaptive probes | 16 | 30 |

[ClockFeedback.lean](ClockFeedback.lean) constructs a deterministic
decision tree attaining both minima simultaneously for this family.
Theorems resources and correct bound every path and prove the verdict.
Theorem necessary rules out fewer than p+1 readings or a window narrower
than 2p, even if the other resource is unlimited. Lean uses a common
window starting at zero. Translations preserve the class of periodic
inputs. Width counts every accessible site between the endpoints,
including sites never read on a particular path.

Read site zero. Scan forward until the first change j among sites
1 through p−1. If a change occurs, read p+j and accept exactly when
it matches j. A p-periodic wave repeats j there. A q-periodic wave
repeats j−1 instead. The change itself is evidence against a half-step
in the q case because a power-of-two cycle admits one only if constant.
If there is no change, read site p and accept exactly when it matches zero.

For fair independent bits in the chosen period block, the first two
readings and a final check are mandatory. Each further scan reading j
from 2 to p−1 happens with probability 2^(1−j). This gives a mean
of 4 − 2^(2−p), a paper calculation. This average need not hold for
correlated patterns. The worst-case bounds require no probability law.

The same observer fails on the 6-periodic word 001001, whose actual
period is three. The fixed-array classification still applies there.
This example limits the early stopping rule. The next construction handles it.

Run `atlas/check-clock-feedback.sh` and
`python3 -B atlas/check_clock_feedback.py`. The latter checks all
period blocks for 3/4, 7/8 and 15/16 plus the negative control.

## Adaptive sampling attains both minima for every adjacent pair

[ClockRotation.optimal](ClockRotation.lean) closes the remaining gap.
For binary streams with period p or q = p+1, p odd and greater than one,
a deterministic decision tree can always decide half-step existence with
q readings inside the first 2p sites. Every correct tree requires at least
that many readings in the worst case and at least that much width.
The factorisation-dependent width penalty for fixed minimum-count arrays
disappears with feedback. The observer still uses the odd part d of q
to choose where to look.

| Periods | Worst-case reads | Minimum fixed width at that count | Adaptive width |
| --- | ---: | ---: | ---: |
| 5 and 6 | 6 | 18 | 10 |
| 15 and 16 | 16 | 226 | 30 |
| 17 and 18 | 18 | 162 | 34 |

### How the observer chooses its window

1. Read sites d−1 through 2d−2. Group these d bits by their indices
   modulo d. Some neighbouring phases on this odd cycle agree, since
   two values cannot alternate around an odd cycle. Choose the least
   s in 0 through d−1 for which phases s−1 and s agree cyclically.
2. Complete the block of p sites starting at s. It already contains
   the initial d sites because 2d ≤ p+1. Reuse those readings.
3. If the block follows the initial d-phase pattern, set t = s.
   Otherwise choose a change between j−1 and j with s < j < p
   and set t = j. Read t+p and accept exactly when it matches t.

A p-periodic input always passes. On a q-periodic input, the first
branch tests the one missing phase of the q-block. Its predicted bit
equals the bit at s by the choice of equal neighbours. In the second
branch the q-input cannot be d-periodic, and the last query repeats
j−1, the opposite of j. A change exists in the initial block if it is
nonconstant. Otherwise s is zero, so any departure occurs before p.

The binary alphabet matters in the odd-cycle argument. The result uses
random access to a fixed snapshot, without charging for travel, memory
or switching. The proof constructs a tree by existence, with constraints
on every branch. The separate [executable implementation](check_clock_rotation.py)
uses the least eligible start and tests against the shift criterion for
all 131,064 binary blocks of lengths 3 through 16, including 001001.

Run `atlas/check-clock-rotation.sh` and `python3 -B atlas/check_clock_rotation.py`.

## A forward-only observer for arbitrary signal values

The binary odd-cycle argument above has a limitation. Three distinct
values can alternate around a triangle without equal neighbours.
[ForwardClock.ordered](ForwardClock.lean) proves a different schedule
for *any* alphabet. It reads q symbols in strictly increasing order
inside sites 0 through 2p−1. It can therefore observe a passing stream
without returning to earlier samples. Decisions can use exact equality
and we allow enough processing time between readings.

Write q = p+1 = d·2^k as before. Read sites 0 through p−3. These include
the first d sites since d ≤ p−2 for the odd p ≥ 3 considered here.

* If sites 0 and d−1 agree, complete the first p sites. If the block
  repeats the d-pattern, test whether site p matches site zero. If it
  breaks the pattern, use the adjacent-change test below.
* Otherwise skip p−2 and read p−1 and p. If site p differs from zero's
  value, the p-periodic candidate is excluded. Read 2p−1, which repeats
  the missing site p−2 under period q. The complete block now decides
  d-periodicity. If site p agrees with zero's value, d-periodicity is
  impossible since p and d−1 are equal modulo d. Use the adjacent-change
  test on the initial block.

For that test take a known change between j−1 and j. Site p+j repeats
j for a p-stream and j−1 for a q-stream. Accept exactly when it repeats
j. This query is always later than the preceding readings.

The theorem states that the last observation resolves all ambiguity
between streams consistent with the earlier readings. Each arbitrary
completion of the first p−2 observations must work for every stream
sharing that prefix. The separate Python decoder implements the choices.
The binary lower bounds still apply whenever two distinct symbols are
available, by restricting inputs to them.

### What changes in high dimension

[ForwardClock.joint](ForwardClock.lean) allows a symbol to be an entire
vector indexed by an arbitrary set. Under the common period promise, a
joint half-step exists exactly when every coordinate admits one. All
q-periodic coordinates with half-steps share d as a period, so a single
phase translation works for the whole vector. This argument requires
the shared period bound. It says nothing about unrelated coordinate
periods growing without bound.

The query count treats one vector as one symbol. It gives no uniform
bound on individual coordinate reads, the cost of exact equality, or
communication between sensors. For noisy physical measurements even
the equality test needs a separate model.

Run `atlas/check-forward-clock.sh` and `python3 -B atlas/check_forward_clock.py`.
The latter checks ordered access, the budget and the verdict for 131,064
binary words, 88,560 ternary words and 87,360 words of two-bit vectors.

## Removing the shared period bound

[Clock completion](CLOCK_COMPLETION.md) gives the contrasting case.
Every finite collection of odd clocks can realise a common half-step by
an ordinary tick. For the bank of all odd periods, the joint half-step
exists only after taking the orbit closure. The same finite observations
are possible on both spaces.
