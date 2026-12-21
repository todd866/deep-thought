# A half-step that no ordinary tick reaches

Set clocks of periods 1, 3, 5, 7, … running together. At tick t the
clock of period p reads t modulo p. Consider two ways of specifying
which collective histories are allowed.

* **Orbit.** Only histories starting at an actual nonnegative integer tick.
* **Orbit closure.** Include every history that can be matched by an
  actual tick on any finite selection of clocks. The matching tick may
  depend on which clocks we select. It must reproduce their entire
  future histories simultaneously.

These two state spaces permit exactly the same records on every finite
collection of clocks, even for an observer with unlimited recording
time. Yet the orbit has **no** square root of the update, while its
closure has **exactly one continuous** square root. A square root here
is a single rule whose second application advances one tick.

## Which state was missing?

Advance each p-clock by (p+1)/2 ticks. Two such moves advance it by
p+1, equivalent to one. For clocks 3 and 5 this gives phases 2 and 3,
both reached at tick 8. Add clock 7, and tick 53 gives phases 2, 3, 4.
Both ticks give exactly the same future on the first two clocks.

For any proposed tick n, inspect clock 2n+3. The ordinary reading is
n and the half-step reading is n+2. This proves the quantifier gap

    for every finite selection there exists a matching tick
    there is no tick that matches every selection.

There cannot be a different half-step hiding on the orbit. Any square
root commutes with the update, so its action on the starting history
fixes its action on every later history. It would advance by some
integer m everywhere, forcing the outcomes at ticks 2m and 1 to agree.
The bank distinguishes these ticks.

## What Lean checked

[ClockCompletion.lean](ClockCompletion.lean) imports the same orbit
definition as [ForwardClock.lean](ForwardClock.lean). For arbitrary
channel sets, alphabets and assigned odd periods it proves the following.

* **finite** uses the product of the periods of a finite selection.
  Shared factors and repeated periods are allowed.
* **existsMid** shows that the coordinatewise rule preserves the closure,
  is continuous there and squares to the update.
* **unique** proves equality on the closure for any other continuous
  root. Approximate its initial image by an integer tick n on the target
  channel and the finite set needed for continuity. Commutation forces
  2n ticks to match one there. Odd periodicity then fixes the half-step
  on that channel. Continuity extends agreement to the whole closure.
* **raw** characterises existence on the orbit by a common positive
  period of the actual histories. Unbounded assigned periods alone
  would be insufficient, since even a constant signal can be given
  arbitrarily large periods.
* **separation** assembles the explicit bank, both root verdicts,
  uniqueness, finite agreement and nonattainment in one theorem.

The formal topology treats each whole channel history as a discrete
coordinate. On the periodic histories in question, a channel has only
finitely many phases, distinguishable in one period. Thus finite
channel agreement gives the usual product topology for discrete
readings. This interpretation is a paper argument. Under a uniform
metric charging one for any channel disagreement, the orbit is already
closed. Results concern the chosen closure and maps on it, regardless
of how a map is defined off that space.

This is an instance of classical inverse-limit clock arithmetic. Its use
here is a modelling check. Local records alone cannot choose between
these state spaces. A unique half-step on the closure does not by itself
supply continuous physical time or imply that nature realises the added
states. Compare the [shielded wave](EDGE_WAVE.md), where the initial
configuration changes. Here the starting history and update stay fixed.

Run `atlas/check-clock-completion.sh` with the pinned Lean toolchain.

## Repeated subdivision does not produce continuous time

A half-step can be continuous in the starting state while finer and
finer fractions of a tick fail to converge to the starting state.
[DyadicClock.lean](DyadicClock.lean) separates the two notions.

For time n/2^k, move a channel of odd period p forward by

    n · ((p+1)/2)^k   ordinary ticks, modulo p.

This gives the original shift at integer times. At k = 1, n = 1 it
is the half-step above. Moves on the same grid compose by addition,
and doubling the numerator and denominator leaves the move unchanged.
The moves stay in the closure. Each output channel depends on just
the corresponding input channel, so each fixed move is continuous
in the finite-channel topology.

For example, clocks of periods 3 and 5 advance by one tick at each of
the times 1/16, 1/256, 1/4096, … because 16 is congruent to 1 modulo
both periods. These time labels approach zero while both readings
remain a full tick ahead.

### Every finite pattern returns arbitrarily close to zero

Fix any finite selection of clocks and take a common odd period P.
At **every** resolution k, the first P positive grid steps reach every
joint history of those clocks that occurs in the closure. To match the
ordinary tick m, take n equal to the remainder of m·2^k modulo P,
using P in place of zero. The numerator stays bounded while the
denominator grows. This covers only compatible patterns. For example,
two identical synchronised clocks cannot be assigned opposite phases.

The theorem revisit gives this uniform bound. Theorems rebase and early
extend the observation to any two states in the same closure. From one,
the selected channels of the other can be matched at a strictly positive
time smaller than any prescribed 1/B, for B a positive integer.

### Consequence for a record

Theorem rigidity concerns a discrete output determined locally by
finitely many channels. The choice of channels may vary with the state.
If, from even one starting state, the output retains its starting value
for all sufficiently small positive dyadic times, the output is constant
on the whole closure. Indeed, the finite evidence for any different
output would recur inside that same time interval.

Thus a time-independent local registration rule cannot give this
subdivision a nonconstant discrete record with a positive holding time.
One could instead add a detector with its own memory, restrict which
times are sampled, or change the interpolation. Those are different
models. The theorem makes no assertion about the speed of physical
oscillators or the emergence of physical time. Even a single nontrivial
odd clock exhibits the obstruction.

Run `atlas/check-dyadic-clock.sh` for the eight theorems. The proof uses
integer inequalities for the time bounds and the finite-channel
definition of the closure. No real-time flow is assumed.

## What a permanent write costs

Can a detector start at zero, change to one at time 1 and stay there
forever? On grid k the deadline is sample N = 2^k. A clocked detector
samples once per step, starts from the specified initial state and
has no external step counter. A detector that already knows the sample
number could simply compare it with N.

[ClockLatch.exactCost](ClockLatch.lean) gives the exact number of
internal states when the detector has access to the full phase n mod P
and P and N are positive.

    minimum states = floor((N−1)/P) + 2 = ceil(N/P) + 1.

At samples 0, P, 2P, … before the write, each visit to the same phase
must have a distinct memory state. Otherwise the deterministic futures
would coincide despite different remaining delays. A later visit after
the write needs one further state. Conversely, count completed cycles
until the deadline and then latch. The proof specifies a deterministic
transition and output on reachable phase-memory pairs by requiring
equal pairs to have equal outputs and equal next states.

| Grid steps per tick | States with phase of period 15 | States with a selectable clock |
| ---: | ---: | ---: |
| 16 | 3 | 2 |
| 256 | 19 | 2 |
| 4,096 | 275 | 2 |

A set of clocks with joint period P may reveal less than the full phase.
The lower bound still applies. The theorem noFixed proves that no fixed
finite list of channels in the odd clock bank and no fixed finite
memory budget can implement this write on every grid. This holds even
with access to the entire selected channel histories at each sample
and a separately chosen transition table for each grid.

### One bit suffices if the selected clock can change

At each resolution choose a clock of odd period greater than N. The
construction uses N+1 when k is positive and period 3 at k = 0.
Start a Boolean latch at zero. At each positive sample, set it if the
current reading of this clock is 1. Never clear it.

On the all-zero initial phases, reading 1 requires the sample number
to equal N modulo the chosen period, since each grid step advances by
the modular inverse of N. Its first occurrence is exactly N. Theorems
firstHit, permanent and consistent prove this using the actual dyadic
clock action. All grids agree on the latch at shared times.

This spends resources outside the latch. It needs an unbounded choice
of periods and an exact phase test. The selected channel depends on
resolution. Only the record is required to agree under refinement.
This does not construct a single resolution-independent detector, derive
the sampling clock, or assign a thermodynamic cost. It illustrates how
a growing external timing resource can replace internal memory for one
specified task.

Run `atlas/check-clock-latch.sh` for all nine results.

## Can a fixed observer recover the sampling scale?

The selectable latch above knows which grid it is on. Remove that
information and allow arbitrary memory instead. With the algebraic
dyadic sampling law, an entire sampled movie on finitely many channels
can be identical at arbitrarily different sampling rates.

| Observed periods | Common period P | Example pair of indistinguishable sample intervals |
| --- | ---: | --- |
| 3, 5 | 15 | 1 and 1/16 |
| 3, 5, 7 | 105 | 1 and 1/4096 |
| 3, 5, 7, 9, 11 | 3465 | 1 and 1/2^60 |

For example 4096 = 39·105 + 1. The inverse of 4096 modulo each
of 3, 5 and 7 is one. Every sample therefore advances these three
clocks by exactly the same phase increment as an ordinary tick.
A longer movie cannot distinguish these grids.

[ClockScale.replay](ClockScale.lean) proves that for each finite
selection there is a positive r such that grids k and k+mr agree on
those channels for every starting resolution k, multiplier m and sample
number n. The proof finds a repeated power of two modulo a common
odd period, cancels the earlier power and uses the resulting scale
symmetry. This argument uses the modular inverse sampling law. It
does not apply automatically to a continuous sinusoid sampled in real
time.

### Why memory alone cannot set a deadline

The detector may know the sample number, remember an unlimited history
and choose channels adaptively. The condition witnessed asks that every
positive decision have some finite set of channels whose agreement at
all sample indices suffices for the same decision at the same index.
The set can depend on the decision. This even allows a certificate to
use an entire future movie. A deterministic algorithm making finitely
many channel queries up to each write and receiving no other clock
information satisfies this condition by replaying the queries.

Theorems arbitrarilyEarly and noDelay show that a single positive
decision must recur at that same index on arbitrarily fine grids.
Consequently a detector that never writes before a fixed positive
deadline on any grid can never write on any grid. Requiring a positive
delay separately on each grid would be weaker. Writing at the first
sample would satisfy that weaker requirement.

### A fixed test without a finite certificate

On the specific bank of all odd periods, compare every current reading
with its reference value one ordinary tick after the starting state.
The reference is supplied. The comparison itself has no grid parameter.
Theorem exactEvent proves that all channels match together exactly when
n = 2^k. A latch retaining that event gives the same permanent record
on every grid. Any false match can be refuted by one sufficiently long
clock. Yet no positive record can be certified by finitely many clocks,
even with their complete movies (theorem noCertificate).

Thus the model separates three resources. A supplied scale can select
one suitable clock. An ideal simultaneous comparison can dispense with
that scale. Arbitrarily long memory of a finite set of clocks cannot
replace either resource here. The infinite comparison is a mathematical
predicate, with no proposed physical implementation.

Run `atlas/check-clock-scale.sh` for the seven theorems.

## Random channel selection and absolute time

Suppose an observer can choose different channels on every run. It
gets no sampling-rate label or external clock. At sample number one it
must decide whether one ordinary tick has elapsed. On grid zero the
correct answer is yes. On every grid k > 0 the elapsed time is 2⁻ᵏ
and the answer is no.

[ClockRisk.coinBound](ClockRisk.lean) proves that such an observer cannot
beat 50% success on every grid if almost every yes at grid zero has a
finite channel certificate. The observer can inspect as many channels as
it likes, with no uniform cap. Each certified yes must still be forced
by some finite selection on that run, holding the random choices fixed.
A fair coin attains 50% on every grid. This is a worst-case statement
over all resolutions. It gives no average-case bound for a preferred
distribution of scales or for a finite range of candidate grids.

### One sequence defeats every finite certificate

For each finite selection there is a positive scale period r. For
m ≥ r, the number m! is divisible by r. Thus the *same* sequence of
grid levels k + m! eventually reproduces the full movie at k on each
finite selection. The index at which agreement starts can depend on
the random choices. The grids themselves do not.

The theorem transfer shows that if the probability of yes at k exceeds
a nonnegative threshold c, then on all sufficiently late grids k + m!
it also exceeds c. The proof groups random tapes by when agreement
holds forever after and uses continuity of probability from below.
Only the yes events at k need finite evidence. A detector that says
yes with probability 90% on grid zero must therefore have a false
positive rate exceeding 89% on all sufficiently late factorial grids.

Theorem coupled treats arbitrary outputs when the entire answer has a
finite certificate almost surely. With the same random tape on both
grids, the probability of different answers tends to zero. This also
bounds the difference in probabilities of any measurable output event.
The common tape is a proof device for comparing distributions. It
assumes the same random law at every scale, with measurable equality
events. No algorithm is given advance knowledge of that tape's queries.

### A concrete random observer

Draw j ≥ 1 with probability 2⁻ʲ, observe the clock of period 2ʲ+1,
and say yes if its first reading after the start is one. This observer
can select arbitrarily long clocks and is always right on grid zero.
At grid level 24, every j from 1 to 4 gives a false positive because
2j divides 24 and 2ʲ is minus one modulo 2ʲ+1. Those choices alone have
probability 15/16. This numerical illustration is separate from the
general proof.

Run `atlas/check-clock-risk.sh` for the four probability and replay
theorems using Mathlib, and `atlas/check-clock-scale.sh` for the
underlying deterministic results.

## Learning a scale without knowing when to stop

A fixed observer can eventually learn the unknown grid level k, even
though it cannot certify a final answer from finite observations.
[ClockLearning.lean](ClockLearning.lean) gives both a learner and a
limitation applying to every deterministic learner of this kind.

### One new reading per stage

Assume the all-zero origin and sample spacing 1/2^k. At stage s,
wait for sample number 2^s and read the channel of period 2^(s+1)+1.
Subtract the integer base-two logarithm of its reading from s, with
subtraction bounded below by zero. Keep the largest estimate so far.

When s ≥ k the sample occurs at ordinary tick 2^(s−k), strictly below
the selected period. The reading is that tick itself. Earlier estimates
are at most s, so they are strictly below k. Thus the running estimate
never decreases, never overshoots and first becomes correct at s = k,
exactly at physical time one. No grid label is used. The observer must
count samples and address clocks of unbounded period with exact readings.

For k = 60, the only changes are as follows.

| Stage | 0 | 6 | 8 | 12 | 20 | 60 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Running lower bound | 0 | 4 | 6 | 8 | 18 | 60 |

The estimate stays at 18 for forty stages. Each stage doubles the
sample index. The observer has a valid lower bound throughout, but
cannot tell from its stability that the bound is now exact.

### Why no finite patience rule suffices

The theorem mimic proves that every finite sequence of estimates at
one level can be reproduced at an arbitrarily large level. Each estimate
must depend on only finitely many channels on that run. Take their
finite union and replay the corresponding movies. This even allows
access to the complete histories of those channels.

Theorem revisions goes further. Choose any desired number of revisions
and any finite waiting rule depending on the displayed estimate and the
start stage of an interval. For every such learner eventually correct
on each level, some single fixed level produces that many successive
strictly increasing wrong estimates, each held for at least its requested
interval, followed by a correct one. Other estimates may occur between
the selected intervals. The proof builds a longer example by preserving
a finite run on a finer grid and waiting for convergence there.

The input can differ with the requested count. No individual run of
a convergent learner changes forever. The theorem concerns displayed
integer guesses and gives no evidence of psychological confidence.
The earlier probability bound asks for a reliable decision at a fixed
sample index. Here the observer can keep revising indefinitely.

Run `atlas/check-clock-learning.sh` for the eight theorems and
`python3 -B atlas/check_clock_learning.py` for the example and 17,028
stage checks across levels 0 through 128.

## Comparing with ordinary rotation

[The cost of continuous interpolation](CLOCK_LIFT_COST.md) checks the
period-three channel against ordinary circle motion. One rotation can
match any finite collection of grids. Its minimum required travel
doubles at each refinement.

## Geometry of the best continuous fit

[Clock radius](CLOCK_RADIUS.md) generalises the period-three obstruction.
Across all positive dyadic samples up to one tick, any error budget
achievable by a single continuous predictor is achievable by one
constant prediction, for observables continuous in the finite-channel
topology. The weighted example gives exact finite and infinite bounds.
