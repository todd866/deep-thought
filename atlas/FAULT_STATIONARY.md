# A stationary clock cannot teach this finite reader

In the [six-state learning experiment](FAULT_CLOCK.md), replace the
designed schedule by any independent stationary stream of cues from a
finite alphabet. The clock may have infinite internal memory, arbitrary
correlations and no repeating period. Its distribution on future cue
streams must be the same at every starting tick. Only the clock has to
be stationary. The reader can start in a designated state.

**No finite-state reader can learn the two populations with vanishing
error under both. On at least one population even the long-run average
of the error probabilities has positive lower limit.** No mixing,
ergodicity or bound on the clock's return times is required.

The positive example uses an external clock with progressively longer
stages. Its special feature is how the opportunities to change the
display evolve. Merely making a clock unpredictable does not suffice.

## A clock-dependent waiting time

Use A and B₁ from [the stopping construction](FAULT_STOP.md), with
correct displays zero and one respectively. Augment the state by the
finite current regime label. For each cue the two chains have identical
transition support, since all sign and label probabilities are positive.
The reader may use independent private randomisation and decide when
to refresh. The full cue stream is independent of these random sources
and the population. Conditional on it we have two time-dependent chains.

Fix a future cue stream w and state s. Let L(s,w) be the *shortest*
number of transitions along any allowed path to display one. Include
zero when already displaying one. Assign infinity if no such path exists.
This is a property of the transition graph and future cues. A path
of length at most H can be checked from the next H cues alone.

Let W(w) be the maximum **finite** L over all states, or zero if none
are finite. W is measurable and finite for every w because the state
set is finite. Infinite waits are handled separately. Write

    late(H,t) = Pr(W(future from t) > H).

For any stationary clock this is independent of t and tends to zero
as H grows. We will show that learning requires it to tend to one as
t grows for every fixed H.

## Why learning forces growing waits

Let a(t), b(t) be the probabilities of an incorrect display at tick t
under A and B₁. Under A let p(t) be the probability that the current
state has infinite wait, given the actual future stream as part of the
event. The reader never sees that future.

For each fixed t, the probability of every allowed initial state and
length-t state path under B₁ is at least cₜ times its probability under
A, conditional on the same cues. One can take the smallest positive
initial ratio times the tth power of the smallest positive edge ratio.
These minima are positive by finite support and the finite cue alphabet.
Integrate over the common cue law. On infinite wait, the display stays
zero forever under either dynamics. Consequently

    b(u) ≥ cₜ p(t)    for every u ≥ t.

Thus if b tends to zero, or merely has lower limit zero, p(t) vanishes
at every t. This transfer concerns a finite state path together with
the external clock. It does not compare probabilities of infinite
sequences of population readings.

Let δ > 0 be the smallest positive transition probability on A across
all cues. Except on infinite waits or W > H, a path to display one
within H ticks has conditional probability at least δ^H. Summing the
probabilities of an incorrect display over that window gives

    Σ_{i=0}^H a(t+i) ≥ δ^H (1 − p(t) − late(H,t)).

If both errors vanish then late(H,t) must approach one. This contradicts
stationarity. More strongly, either b has positive lower limit, or p is
identically zero. In the second case choose H so late(H,0) ≤ 1/2.
Disjoint windows give lower limiting average error on A at least
δ^H/(2(H+1)). This constant depends on the reader and clock.

## The two limits in the successful schedule

For the [six-state reader](FAULT_CLOCK.md), start with display zero
and an already recorded hit. The next stage marker publishes zero and
clears the hit. The *second* stage marker is the earliest possible
success, attainable by reading only plus signs in the intervening stage.
This gives a finite wait at least as long as a complete stage, whichever
tick we start at. Hence W grows without bound along the designed clock.
This is a necessary condition here. It does not by itself imply learning.

There is a subtle distinction between this schedule and a stationary
approximation. Sample a start uniformly among the first N ticks. Every
fixed-length cue window converges in law to ordinary ticks alone by
the zero density of markers. In the limiting all-ordinary clock, a
zero display can never change, so its wait is infinite and W is zero.
Along the original clock the finite waits diverge. Replacing a clock
by its limiting short-window statistics loses the distinction.

## Verification scope

[Lean](FaultStationary.lean) checks existence of a finite common horizon
for reachable states, window convergence, transfer of zero error, the
necessary waiting-time limit and the stationary contradiction given
the two probability bounds. [Audit](check-fault-stationary.sh).
The conditioning, bounds and average-error corollary are paper proofs.
[Code](fault_stationary.py) computes shortest paths in the phase and
reader graph. [Tests](test_fault_stationary.py) cover every word of
period one through four, random phase and growing stages. This is
an obstruction for a specific observation problem with a finite reader
and an independent cue stream. It says nothing about clocks that
receive feedback from the reader or encode the population directly.

[Deterministic clocks](FAULT_RETURN.md) must identify every starting tick by a finite cue word to support this learning task.
