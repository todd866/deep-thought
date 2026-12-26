# A clock that teaches this task must reveal its age

Take the [finite reader](FAULT_CLOCK.md), the same two populations
and a **fixed deterministic cue stream** independent of the data.
If its error probability tends to zero on both populations, then

    for every starting tick t there is a finite length L(t)
    such that the cue word starting at t of length L(t)
    occurs nowhere else in the stream.

This includes a deliberately prepared clock with a known starting
phase. It does not require stationary sampling. The length can depend
on the tick and must be unbounded for a finite alphabet. The claim is
uniqueness within the specified stream. It supplies neither a universal
decoding algorithm nor a finite reader that knows its own age.

## From statistical learning to a property of a word

Use the finite augmented state graph of [the stationary analysis](FAULT_STATIONARY.md).
For each state and starting tick, look at the shortest allowed path to
a display of one. Ignore states from which that display is impossible.
The largest remaining distance W(t) must tend to infinity.

Indeed, at any fixed t, a positive probability under A of never being
able to display one again would imply a positive error floor on B by
common finite-path support. Thus such states have zero probability
under A. If W(t) ≤ H infinitely often, each such window of H+1 ticks
has total A error probability at least δ^H, where δ is the least
positive edge probability. This contradicts convergence to zero.
Equivalently for every H, at every sufficiently late tick some state
can reach one eventually but cannot do so within H. This is the
hypothesis called `escapes` in the Lean file.

## The finite graph forces a timestamp

Fix any tail of the stream. Among its finite words, choose one minimising
the number of states unable to reach one by the end of the word. Count
a state already displaying one as reaching it immediately. The count
has a minimum because there are finitely many states.

At every occurrence in this tail, extending the chosen word can only
remove states from that set. Minimality forbids removing even one.
Thus every finite first-hit distance there is at most the word length.
Since W tends to infinity, the word occurs only finitely often.

Now take any start t. A long enough prefix of its future includes that
rare word from the tail starting at t. This leaves only finitely many
possible starts for the prefix. No two infinite futures coincide, since
that would give a periodic tail in which every word recurs forever.
Extend the prefix past a first mismatch with each remaining competitor.
The resulting finite word identifies t uniquely.

In particular, even an arbitrarily sparse return of every finite word
rules out learning in probability. Bounded gaps are unnecessary here.

## Consequence for the reversible odd oscillators

The [odd oscillator bank](ODD_SPECTRUM.md) has no global period. Yet
[every finite locally sensed word returns](LOCAL_RETURN.md), even through
a finite reversible processor. A different finite sensing depth at
each tick is allowed. Hence this clock cannot drive a finite reader
that learns the present task, at any prepared phase with that return
property. Increasing the available local periods alone cannot fix it.

More generally, suppose a hidden orbit returns arbitrarily close to
each past state at arbitrarily late times, its evolution is continuous,
and the finite-valued sensor is continuous at every visited point.
For any finite word, intersect the finitely many open neighbourhoods
that guarantee its successive letters under the corresponding iterates.
A later return to that neighbourhood repeats the word. Therefore the
same obstruction applies. Reversibility alone does not imply recurrence.
The result constrains a readout on a recurrent orbit, without requiring
irreversible microscopic laws.

## A concrete decoder

In the successful sparse clock, stage j lasts j² Mⱼ ticks. Successive
lengths strictly increase. From any starting tick, wait for two stage
markers including a marker at the start if present. Their separation
identifies the first marker's stage j. Sum all earlier stage lengths
and subtract the wait for the first marker. This gives the original
tick. The external decoder uses growing counters. The six-state learner
itself never performs this calculation.

[Lean](FaultReturn.lean) proves replay, extension, the minimal-word
argument, transient words, distinct futures and finite timestamps
from the graph condition. [Audit](check-fault-return.sh). The statistical
reduction and recurrent-orbit corollary are paper arguments.
[Decoder](fault_return.py) and [tests](test_fault_return.py) exercise
stage boundaries and interior starts. Timestamp uniqueness is necessary.
No sufficiency claim is made.

[The sweep counterexample](SWEEP_READER.md) shows that the finite timestamp property is insufficient for learning.
