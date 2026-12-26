# A distant edit can stop a perfect clock

In the [two-layer exchange rule](EXCHANGE_PULSE.md), a vertex pulses
when it sees any blank. If one vertex on a finite connected graph
pulses every third update forever, **the whole graph has period-three
pulses**. Vertices can have different phases. That freedom is what
allows the [signed clock](EXCHANGE_ROTOR.md) to drive a program.

A single change at a leaf can rule out that rhythm everywhere. The
effect can stay invisible to an observer for an arbitrarily long time.
This is a statement about exact long-run timing. A clock with missed
ticks, a slower current or an error-correcting reader is a different
question.

## Four observations per slot

For each edge classify the pair of trits in the previous and current
layers. The rule excludes two blanks on the same edge. Each class has
two microscopic representatives. A site with a B on an incident edge
pulses now. It cannot also see an A. An edge is blocked if either
endpoint pulses now.

| Tag | Pair | Next if clear | Next if blocked |
|---|---|---|---|
| A | Blank then bit | S | Impossible |
| B | Bit then blank | Impossible | A |
| S | Same bit twice | B | D |
| D | Two different bits | D | S |

This projection is exact. The full rule never consults the hidden bit
to decide the next tag. It remains reversible on the microscopic state.

## A timing constraint passes from one neighbour to the next

Suppose u pulses at times 0, 3, 6 and so on. Inspect one of its edges
at those times only. At each inspection A is excluded. In the order
S < B < D, the tag can only stay put or rise. Directly applying the
table three times gives the following possibilities.

| Tag now | Possible tags three updates later | If unchanged, the other endpoint must pulse at offset |
|---|---|---:|
| S | S, B or D | 2 |
| B | B or D | 0 |
| D | D | 1 |

For instance, D at a pulse of u becomes S. Unless the other endpoint
pulses one step later, S becomes B and u would pulse a step too early.
The forced block makes D again, and the next clear step preserves it.

The inspected tag can rise at most twice. After the last rise, the
other endpoint must pulse at the indicated offset in every block.
Two consecutive pulses are forbidden, so these pulses fix its entire
eventual rhythm. The argument applies along any finite path, even on
an infinite graph. The time at which the rhythm settles can depend on
the vertex. This implication assumes the original vertex keeps pulsing
on schedule. It gives no attraction from arbitrary starts.

In a finite system the complete update is a permutation. Every state
returns, so every eventual rhythm already held from the beginning.
The tag at each inspection must then be constant. Disconnected components
can behave independently.

## A local obstruction

Replace the pair on every edge incident to a chosen vertex by two
different bits. At most one trit on each such edge needs to change.
No new blank is introduced, so the edited history is allowed. This
vertex sees no blank in the previous or current layer. The D row of
the table ensures it sees no blank in the next layer either. These
three consecutive silent layers rule out a perfect three-step clock
anywhere in the finite component. At a leaf it takes just one trit.

## How long the fault can hide

Take a path of 2m+2 vertices, m ≥ 1. The central edge is numbered m
starting from zero. Observe its two endpoints. Superscripts on letters
mean repetitions. A fault-free preparation has the word

    B^m D S^m.

The two observed flags repeat 10, 01, 00. Replace just the leftmost B
with D by filling its current blank with the complement of the previous
bit. At update 3k, for 0 ≤ k < m, the edited word is

    A^k D B^(m−1−k) D S^m.

For k+1 < m, the next two rows are

    S^(k+1) A^(m−1−k) S B^m
    B^(k+1) S^(m−1−k) D A^m.

The next update reproduces the first row with k increased by one.
The middle flags agree through all these complete blocks. At k = m−1
the last B to the left of the centre has disappeared. The first
disagreement occurs at index **3(m−1)**, counting from zero. The edited
pair reads 00 where the original reads 10.

Thus any prescribed finite observation window, even one showing many
correct clock cycles and program steps, has a legal extension of this
kind that eventually fails. On a 256-vertex path the first 378 readings
agree. The initial configurations differ at just one trit.

## How many starting states work?

Take one slot per edge and choose uniformly among allowed pairs of
microscopic layers on a finite connected graph with at least one edge.
Each allowed tag assignment has the same multiplicity, two choices per
edge for a surviving bit. There is no assumption of attraction from
other preparations.

Give every vertex a phase 0, 1 or 2, the index of its next pulse counting
the current layer as zero. In a perfectly timed component the tags at the
current layer are forced by the phases of the two endpoints.

| Phases (unordered) | Tag |
|---|---|
| 0, 0 | B |
| 2, 2 | A |
| 1, 1 | S |
| 0, 2 | S |
| 0, 1 or 1, 2 | D |

To obtain the first row and the two rows involving distinct phases
including 0, use the unchanged-tag column of the inspection table.
Advance those cases once or twice for the remaining rows. Every vertex
must have a neighbour with the same phase to witness its pulse. Conversely
that condition suffices. Decrease both phases by one modulo three. The
table then gives exactly the next tag under the update, and any vertex
due to pulse has a B. No other vertex has one. The phases can be recovered
from a single tag configuration by looking for an incident B, then an A,
then assigning phase 1 if neither occurs. This counts each preparation once.

On a path of n vertices, the allowable phase words are precisely the
three-colour words whose constant runs have length at least two. For r
runs the lengths have binomial(n−r−1,r−1) choices and the colours have
3·2^(r−1) choices. Summing gives 2^(n−1) + (−1)^n. Equivalently their
generating function starting at n=2 is 3x²/(1−x−2x²).

Three of those words have a common phase everywhere. Every other one
has adjacent observers producing the maximal signed tick in one
orientation. This counts availability *somewhere* on the path. It does
not preselect an observer pair. The denominator is the number Zₘ of
allowed tag words on m=n−1 edges. Only adjacent AB and BA are forbidden.
Appending S or D is always allowed. Appending A or B is allowed unless
the previous letter is its opposite. Separating the two end types gives

    Z₀ = 1,   Z₁ = 4,   Zₘ = 3Zₘ₋₁ + 2Zₘ₋₂.
    P(maximal clock somewhere) = (2^(n−1) + (−1)^n − 3) / Zₙ₋₁.

| Vertices | Favourable tag words | All allowed tag words | Probability |
|---:|---:|---:|---:|
| 4 | 6 | 50 | 12% |
| 10 | 510 | 102,010 | 0.500% |
| 20 | 524,286 | 33,499,369,418 | 0.00157% |
| 32 | 2,147,483,646 | 139,543,398,744,318,122 | 0.00000154% |

The chance decays exponentially since the denominator grows by an
asymptotic factor (3+√17)/2 per extra edge, above two. This says little
about imperfect clocks. In particular, a nonzero mean current can survive
missed ticks. That is a separate observable from maximum rate.

## Other geometries

For a finite connected graph of maximum degree Δ, choose an independent
set of at least n/(Δ+1) vertices by greedily choosing one vertex and
removing its neighbours. Their incident edge sets are disjoint. Even
conditional on the exterior of one star, the all-D assignment is
allowed and has probability at least 4^(−Δ) under uniform sampling.
Exposing the stars successively bounds the probability of any perfect
rhythm by (1−4^(−Δ))^(n/(Δ+1)). This bound is loose and does not use
independence of the star assignments.

The implication for an individual infinite graph is weaker than for
a finite permutation. A disturbance can leave a region forever.
Under a stationary law, however, the event of eventual three-step
pulsing has the same probability as pulsing in one fixed phase from
the start, allowing a choice of the three phases. Indeed the events
of being locked from time t increase with t and have the same
probability by stationarity. On a countably infinite connected graph
of bounded degree, any one eventual perfect clock would thus force the
whole graph to be timed from the start, almost surely. With the same
uniform local conditional law the disjoint-star bound tends to zero.
This uses stationarity and local sampling assumptions explicitly.

## Verification boundary

[PulseRigidity.lean](PulseRigidity.lean) imports the actual two-layer
dynamics. It checks the tag update, timing implication along arbitrary
finite paths, finite recurrence, the obstruction and the travelling
fault equations for rows with a constant right tail. The path count
and distribution arguments are paper derivations. [Exact tests](test_pulse_rigidity.py)
compare microscopic and tag dynamics, enumerate all orbits through
eight path edges and check additional graphs and a disconnected control.
Run `sh atlas/check-pulse-rigidity.sh` and
`sh atlas/check-tests.sh -p test_pulse_rigidity.py`.
