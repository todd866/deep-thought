# Many readable phases from one frequency

[Lean](GapOrbit.lean) · [Enumeration](test_gap_orbit.py) · [Lower bound](GAP_WORDS.md)

For a fixed detector and translation on d circles, vary the initial
phase to produce every schedule of one- and two-step gaps totalling m.
Require a registration at both ends. At every intended event, moving
each phase by less than 1/q turn must leave the event on. Silent samples
are exact. This is the one-sided convention used in the lower bound.

## Twenty steps

For m = 20 and q = 10, the minimum is **five phase coordinates**.
The Lucas lower bound requires at least 15,127 cells. Four coordinates
give 10,000. The construction below fits all 10,946 schedules in five
coordinates with 100,000 cells. This conclusion combines a Lean bound
and transfer lemma with a finite enumeration, not a Lean formalisation
of the enumeration.

## The oscillator and the readout

Advance by 1/q, 1/q², …, 1/qᵈ turns. The first qᵈ points from zero
are pairwise separated by at least 1/q in maximum circular distance.
Paint the open balls of radius 1/q around event points. This reads any
chosen binary tape exactly on the orbit and gives the stated one-sided
margin. With radius 1/(2q), both answers are robust to errors strictly
below 1/(2q). The detector can be extremely complicated.

Lean proves that placing the schedules in separate blocks always works
when qᵈ ≥ (m+1) Fₘ₊₁ for m ≥ 2. Together with the Lucas lower bound this
pins down the exponential growth rate of the required cell count.

A tighter paper construction uses overlapping windows. Vertices are
length-m strings without 00. Edges are length-(m+1) strings with no 00
even across their ends, from prefix to suffix. Every vertex allows an
incoming and outgoing 1, and both allow a 0 exactly when the two endpoint
bits of the vertex are 1. Appending ones reaches the all-ones vertex,
and prepending ones gives paths from it to every vertex. An Euler tour
therefore reads every edge once. Each desired schedule including its final
event is an edge. Copying the first m bits at the end gives a linear tape
of length Lₘ₊₁ + m. For m = 20 this uses 24,496 positions. Set unused
positions to zero. The Python tests check all windows and schedules for
2 ≤ m ≤ 21 and all 99,999 nonzero phase differences for the example.

## Where the precision went

Lean proves the orbit factors through one generating phase. Its coordinates
are integer harmonics q^(d−1), …, 1 of that phase. For five decimal phases,
a change of 0.00001 turn in the generator advances the whole array one
tick. At a transition from event to silence no guaranteed input tolerance
can exceed that. This coexists with tolerance of errors below 0.1 turn
at the individual outputs for an event. Input noise is magnified by the
harmonics. The construction assumes exact rates, a prepared starting
phase and a fixed detector storing the tape. It establishes no energy or
computational efficiency claim.

Run `atlas/check-gap-orbit.sh` and
`python3 -B -m unittest atlas/test_gap_orbit.py`.
