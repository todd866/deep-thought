# A single damaged bit forces an eleven-phase clock

Take a stationary binary source. The reader knows the source law, sees a
contiguous clip in either direction, and must identify direction even if
one unknown bit has been flipped. Shortest possible clip length **10**.
At this length **every qualifying source has an observable period-11 phase**
and the largest clean entropy rate is **1/11 bit per update**.

In particular, the periodic factor here follows from robustness at minimal
length alone. It requires no optimisation of the message rate. Compare the
[noiseless six-bit optimum](ARROW_CAPACITY.md).

## A clock with one writable slot

Up to reversal and phase, the complete sequence must consist of blocks

    ?1011100010

Each question mark is free. Ten positions are fixed. With iid fair choices
and a uniform initial phase this gives a stationary process. Its two-sided
history shift is invertible and almost surely never repeats. The visible
phase still cycles exactly. A single flip can erase the message distinction.
The guarantee protects playback direction only.

## Why the bound is sharp

Let S be the positive-probability clip support. The radius-one Hamming
balls around S must be disjoint from those around its reversal. Equivalently
every forward word differs from every reversed word in at least three places.
At distance two, changing one of the differing positions gives a common
received word. At distance zero or one the unaltered first word suffices.

At length nine, enumerate the possible first words and append either bit
while checking the new window against itself and all preceding windows.
Ten windows can coexist, eleven cannot. Thus even a single 19-bit string
cannot pass throughout. Stationarity ensures each of its windows belongs
to S almost surely. Any shorter reader could use the prefix of a nine-bit
clip, which is a valid shorter clip in either orientation.

At length ten, take nine-bit suffixes as vertices. Each allowed ten-bit
edge carries its stationary probability. Balanced flow decomposes into
simple cycles by repeatedly subtracting the minimum flow on a cycle.
The [enumeration](test_arrow_repair.py) starts at every possible least
vertex and branches on both bits until a return, a repeated vertex or a
distance violation. It finds just four possible simple cycles. They are
the two constant choices of the writable slot above and their reversals.
The only compatible pairs are the two choices in a common orientation.

In the forward union only vertex 011100010 branches. Both paths return
there after eleven steps with no earlier visit. Every vertex lies on these
paths. Consequently every bi-infinite supported trajectory has exactly
the stated form. In the reverse orientation read the same argument backwards.
The marker (reversed when appropriate) locates phase from a finite clean
window. In particular the stationary phase is uniform and its complex
exponential has a nondecaying periodic correlation. Such a source cannot
be mixing, even if successive writable bits are independent.

A clean N-bit block therefore has at most 11 times 2^ceil(N/11) possibilities.
Conversely conditional on phase, independent fair slots give at least
floor(N/11) bits of entropy. Dividing by N gives the sharp rate. The choice
of source orientation is fixed by the known law.

[Lean](ArrowRepair.lean) checks the distance triangle inequality, block
return, all 21 clean clips against all reversals, and the one-error
separation implication. [Audit](check-arrow-repair.sh). Python checks the
nine-bit obstruction, cycle classification and branch structure. The
stationarity, clock factor and rate arguments are on paper.

[An eleventh observation](ARROW_SLIP.md) permits mixing with the same error guarantee and arbitrarily rare departures from this clock.
