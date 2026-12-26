# What gives a reversible memory a direction?

Three writers share a cell. Each brings a bit to its own slot and takes
away what was there. Nothing is destroyed. Two writers can arrive in
either order and get exactly the same results, including what they
take away. A writer returning to its own slot can overwrite its old bit.

Give each slot a third possible value, blank. Let the writers bring
only bits. **The values can change either way, while the set of writers
represented in the cell can only grow.** The asymmetry is in which
exchanges are admitted. Blank cells supply the capacity to witness it.

## Order without choosing a clock

A configuration is a partial assignment x of bits to n named slots.
Write F(x) for the occupied slots. Join x to y by a directed edge
whenever one exchange with an incoming bit can take x to y. The full
exchange, including the outgoing symbol, is its own inverse. Projecting
to the cell and restricting the inputs gives the following exact order.

    y is reachable from x  iff  F(x) ⊆ F(y).

Every write preserves occupied slots. Conversely, write the desired
value into every slot of F(y). This overwrites every old value and
leaves every desired blank untouched. Two configurations therefore
reach each other exactly when they have the same occupied slots.
Collapsing mutually reachable states gives the Boolean lattice of
subsets of the writers. Its rank counts first visits. It cannot count
rewrites, distinguish A-then-B from B-then-A, or order two incomparable
subsets such as {A} and {B}. A history has at most n strict increases
in one cell. This describes a partial order, with no duration assigned.

**Control.** Allow incoming blanks and any assignment can reach any
other. The order collapses to one class. More generally, let any
permutation act on a finite cell paired with a finite carrier. If
readiness survives *every* input, the permutation sends the set of
ready pairs into itself. Finiteness and injectivity force it to cover
that set, so no incomplete pair can enter. This applies separately
to every named port. In the prepared example the first completion
exports a blank. Undoing it requires that blank as an input.

This is a candidate mechanism for a direction *relative to a supply of
prepared carriers*. The graph already distinguishes allowed inputs.
It leaves open why different writers share that restriction. A boundary
condition on an entire configuration could play this role without a
prior clock. Explaining the boundary condition remains the central
problem. An infinite substrate alone implies none of these restrictions.

## What a cell must remember

Require a deterministic local device, after every finite sequence of
visits, to display either “incomplete” or a Boolean function f of the
latest bits. Every argument must matter for some choice of the others.
Allow arbitrary revisits, no external workspace and no access to past
outgoing symbols. The minimum number of cell states is **3ⁿ**.

Prepare each possible partial assignment. If two differ at port i,
overwrite every other port identically with a choice making f sensitive
to i. An absent value gives “incomplete” and the two bit values give
opposite answers. No two preparations can have reached the same state.
The swap cell attains the bound. This is a distinguishable-continuations
argument of the kind used in finite automata minimisation.

For three inputs take f(a,b,c) = c XOR (a AND b). The complete map
(a,b,c) ↦ (a,b,f) is a nonlinear reversible gate. Eight states suffice
to encode a full triple. **Twenty-seven are necessary even for the
single output bit plus readiness** under the stated contract. Readiness
means all three have visited. It says nothing about further visits.

There is a useful negative control for the eight-state variant. Initialise
all slots with independent fair bits, and use independent fair payloads
and routes independent of the bits. Conditional on the routes at a fixed
snapshot, each slot holds either its initial bit or its latest payload.
These are distinct independent bits. Even after applying the gate the
snapshot is uniform and reveals nothing about which writers visited.
This argument concerns one snapshot. Watching the cell change can reveal
more. Starting with zeros instead gives different, overlapping laws.

## Where three spatial dimensions enter

Put one such cell at every site of the cubic lattice in d dimensions.
Let three independent simple symmetric nearest-neighbour walks start
at fixed sites. Each writes on arrival, including its starting site.
Use a fresh carrier for each visit and retain the spent symbols to undo
the exchanges given the routes. Each stream has its own order. Any
interleaving that eventually processes every visit works.

Call a site permanent and shared if all three visit and, after some
finite prefix, none ever returns. This definition deliberately excludes
unchanged values that continue to be overwritten. It can only be
certified retrospectively from the paths.

| Dimension | Almost sure outcome |
| --- | --- |
| 1 or 2 | Every site is revisited indefinitely. |
| 3 | Infinitely many shared sites each receive a last visit. |
| 4 or higher | Only finitely many sites are shared by all three. |

This is a direct corollary of [Pólya's recurrence theorem](https://math.mit.edu/classes/18.095/lect2/notes.pdf)
and [Erdős and Taylor, Theorem 2(ii), p. 243](https://combinatorica.hu/~p_erdos/1960-16.pdf#page=13).
In three dimensions, countably many sites each have finitely many visits
almost surely. On the same event, the intersection of the three ranges
is infinite. Each shared cell eventually retains the three last payloads,
regardless of the relative arrival order. No common tick is needed.

Requiring simultaneous meetings changes the conclusion. At equal
step k the probability of coincidence is at most the product of two
maximum point probabilities, O(k⁻³) in three dimensions by the
[lattice local central limit bound](https://www.math.uchicago.edu/~lawler/srwbook.pdf)
(Chapter 2). The sum is finite, so almost surely only finitely many
such meetings occur. Memory lets spatial overlap do work even when
the writers miss each other.

Why choose three? Every permutation of two bits is affine over the
binary field. There are 6 invertible linear maps and 4 translations,
accounting for all 24 permutations. Three bits suffice for a nonlinear
permutation. Linking this to three independent writers assumes one bit
per writer, a single gate on the full payload, and no auxiliary bits.
Two walks still share infinitely many sites in four dimensions by
Theorem 2(i). Different carrier capacities, staged gates, dependent
routes and continuum paths change the question. This conditional
lattice result assumes spatial geometry and local path order. It
does not derive spacetime or an initial orientation from reversibility.

## Verification

[MeetingCell.lean](MeetingCell.lean) proves the state minimum, port
laws, readiness obstruction, gate properties, reachability classification
and last-visit semantics. [Finite checks](test_meeting_cell.py) include
all 560 interleavings of an eight-visit example, exact snapshot laws,
and enumeration of 46,656 triples of two-step walks. The infinite-walk
claims use the cited literature and the argument above. The simulation
checks finite cases only.

Run `sh atlas/check-meeting-cell.sh` and
`sh atlas/check-tests.sh -p test_meeting_cell.py`. See also
[the clock carried by a permanent switch](KNOT_REGISTER.md) and
[the unoriented tree archive](CUT_ARCHIVE.md).
