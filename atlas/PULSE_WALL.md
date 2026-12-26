# A local clock can run inside a disordered reversible network

The fastest [two-sensor clock](EXCHANGE_ROTOR.md) advances once in
three updates. Its exact timing [constrains the whole connected
component](PULSE_RIGIDITY.md). Here the same exchange rule advances
a reversible program once in six updates, with no timing assumptions
on the exterior. The two sensors are adjacent.

Three is the **minimum lattice dimension for a particular finite
support** used in this construction, with one slot per nearest-neighbour
edge. This is a theorem about a specified graph and rule. A chain with
three parallel slots on selected links also works. The result gives
no general selection principle for physical space.

## What protects the clock?

Each edge stores two consecutive trits. A means the older trit is blank,
B the newer one is blank, S two equal data bits, D two different bits.
A vertex pulses when it sees a B. The initial pair is legal exactly when
no vertex sees both A and B. The original [microscopic update](EXCHANGE_PULSE.md)
is reversible. Its projection to these four tags is exact.

| Tag | One endpoint or both pulse | Neither pulses |
|---|---|---|
| A | Impossible | S |
| B | A | Impossible |
| S | D | B |
| D | S | D |

Call a set of vertices a wall in its active phase if every vertex has
an internal edge of each type B, S and D. In its other phase require
A, S and D. Other incident edges are unrestricted subject to legality.

* B forces each site to pulse. The three types become A, D and S.
* A forces each site to stay silent, including at the boundary. The
  three types become S, D and B.

This proves indefinite alternation under arbitrary **legal initial
conditions outside the specified contacts**, on finite or infinite graphs.
Changing the rule, forcing an illegal input during evolution or damaging
a required contact is outside the guarantee.

## Why three directions?

Suppose a vertex receives internal B pulses at updates 0, 2 and 4.
An edge witnessing the first pulse must have tags B, A, S. At update 2
the vertex pulses, forcing that S to become D. At update 4 the edge
can only be S or D. It supplies neither later pulse. The second edge
also cannot supply the third. Thus three different internal edges
are necessary, even for just these three pulses.

On the integer lattice take a vertex of a finite nonempty set that
minimises the sum of its coordinates. All its internal neighbours
must lie in positive coordinate directions. In dimension d this gives
at most d edges. Hence **d ≥ 3** if all sites receive the three internal
pulses. In three dimensions the eight corners of a unit cube suffice
for a wall. Assign B, S and D to its edges by axis. In higher dimensions
the same cube fits in a coordinate slice.

The bound is for internally witnessed alternation. Infinite walls,
wraparound boundaries, multiple slots, different rhythms and different
rules are separate cases.

## From two boundaries to a program

Place two adjacent sensors u and v between two walls of opposite phase.
Every other neighbour of u lies in the left wall and every other
neighbour of v in the right. Each sensor has a contact to its wall.
Within each column of contacts in the table, all tags agree.

| Phase | Left wall | Left to u | u to v | v to right | Right wall | Sensors |
|---:|:---:|:---:|:---:|:---:|:---:|:---:|
| 0 | on | B | D | S | off | 10 |
| 1 | off | A | S | B | on | 01 |
| 2 | on | S | D | A | off | 00 |
| 3 | off | D | D | S | on | 00 |
| 4 | on | D | D | D | off | 00 |
| 5 | off | S | D | D | on | 00 |

The table closes under the original rule. Its phase column is a proof
index. The machine only reads consecutive sensor pairs x and y. It
applies a supplied permutation P for 10 → 01, its inverse for 01 → 10,
and otherwise waits. In any six consecutive updates exactly one
forward instruction executes. The joint evolution is a permutation.
With the earlier [two-lane tape](EXCHANGE_ROTOR.md), after 6n updates
the head is at n and the first n payloads have changed lanes. Memory
capacity, data and the program are supplied. The clock needs no reset
or ongoing external timing signal.

An important constraint comes from running the same argument backwards.
Exchanging the two layers interchanges A and B, leaving S and D fixed.
Swap the two sensors and their walls as well. Phase t then becomes
2−t modulo six. One forward update in this description is one backward
update in the original one. Thus the precise six-phase pattern holds at
one update **if and only if** it holds at the next with the phase advanced.
The exterior cannot create it either. This applies to the stated local
certificate, even on an infinite graph. A different mechanism would be
needed to explain the formation of such an arrangement.

## How fast can the protected contacts run?

For x,y consecutive sensor pairs use the same signed current
J(x,y) = x₁y₂ − x₂y₁. Consider only the left wall, and assume the
left contacts share one tag. They keep sharing a tag because they all
see the same two pulse flags. No right wall or agreement among the
middle contacts is needed for the upper bound. A positive tick must
start at 10. A B on the middle contact would pulse both sensors, so
the left contacts must supply that B.

Assign a number C to the shared left tag and left wall phase.

| Wall | A | B | S | D |
|---|---:|---:|---:|---:|
| Active | impossible | 5 | 1 | 3 |
| Silent | 0 | impossible | 4 | 2 |

The transition table gives 6·1{B} + C(next) ≤ 1 + C(now).
Summation therefore gives at most floor((n+5)/6) positive ticks over
n updates. The same upper bound holds for net forward ticks. The table
above attains it starting at phase zero. Swapping the roles gives the
corresponding reverse bound when the right contacts agree. This speed
limit depends on the alternating boundary and common contact tag.

## What the relative phase buys

For a small realisation, use a path on six vertices with three slots
on each end edge and one on each of the three interior edges. Fix
the left triple to BSD. Compare right triples BSD and ASD. Enumerate
all legal tag assignments on the middle three edges. Each assignment
has the same number of microscopic realisations. The entries count
starting assignments, including different starts on a common orbit.

| Initial wall phases | No ticks | +1/6 | −1/6 | +1/8 | −1/8 |
|---|---:|---:|---:|---:|---:|
| Same | 31 | 0 | 0 | 0 | 0 |
| Opposite | 16 | 3 | 3 | 4 | 4 |

The same-phase obstruction has a simple explanation. A tick in either
direction needs the first wall to pulse on one update and the other on
the very next update. A middle B pulses both sensors and cannot contribute
a tick, since both must then be silent. In the opposite-phase case,
14 of 30 allowed starting assignments advance in one direction without
ever stepping back. Each direction has the same number of starts. Opposite
phase permits computation here without determining its sign.

## A finite pattern inside an ordinary cubic lattice

The [36-site construction](test_pulse_lattice.py) fits inside a 4 × 3 × 3
box. Divide it into two 2 × 3 × 3 halves. The two facing centres are
the sensors. The other 17 sites in each half form one wall.

On each 3 × 3 face mark the eight perimeter edges alternately S and D.
Join corresponding perimeter sites through the thickness of the half
with the wall's active tag B on the left or A on the right. The back
centre has four spokes. Give them that wall tag, S, D and D. Thus every
wall site has all three required internal tags. The central sensors
have one shared edge and five contacts apiece. Give those edges the
phase-zero tags from the table. Leave every other edge touching the
box quiet, either S or D. This is compatible with any legal assignment
on the remaining edges. Changing distant initial conditions cannot
change the clock. This is persistence of the local signal in a network
that can remain active elsewhere.

### Occurrence under random preparation

Consider uniform legal microscopic pairs on a large simple cubic torus,
one slot per edge. This gives the uniform tag law because each tag has
two bit realisations. Of the 141 edges touching the box, 67 are assigned
specific tags and 74 may take either quiet tag. Conditional on any
admissible exterior, at least 2^74 of at most 4^141 completions work.
Hence the conditional probability is at least 2^(−208).

Pack M boxes with at least one unused layer between them, also across
the periodic boundary. Their incident edge sets are disjoint. Exposing
one box at a time bounds the probability of no such clock by

    (1 − 2^(−208))^M.

This uses a uniform conditional lower bound. The boxes need not be
independent. M can grow proportionally to the volume. Thus the chance
of at least one such local clock tends to one. Meanwhile the chance
of a maximal three-step pulse anywhere tends to zero by the
[bounded-degree obstruction](PULSE_RIGIDITY.md). The numerical lower
bound here is extremely small. It gives no useful estimate of the size
at which clocks become common. This is a statement about initial
conditions, with no spontaneous selection of a preferred direction.
It does not imply that a random network also supplies a reader or tape.

## Verification boundary

[PulseWall.lean](PulseWall.lean) checks the two-phase invariant,
the three-slot necessity, the lattice dimension lower bound, the
unit-cube witness, the conditional six-phase evolution, program and
tape, the backward implication and the sharp signed rate bound.
[Microscopic tests](test_pulse_wall.py) check the parallel-slot
example, exterior variants, deletion control and finite census.
[The lattice tests](test_pulse_lattice.py) check the complete incidence
and support conditions of the 36-site example and exercise the original
permutation with additional exterior sites. The lattice layout and
probability argument are outside Lean. No global update order is
derived. The reversible permutation still supplies the order of change.

Run `sh atlas/check-pulse-wall.sh` and
`sh atlas/check-tests.sh -p 'test_pulse_*.py'`.
