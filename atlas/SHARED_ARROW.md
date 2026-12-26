# Can local records agree on a direction without choosing a future?

In a model of overlapping memories every local direction is a fair coin.
Yet two distant records on the cubic lattice agree with limiting probability
**greater than 68.8%**. With the same local rule on the square lattice that
probability tends to **50%**. The comparison concerns the equilibrium
ensemble specified below. No direction is favoured by the counting law.

The essential distinction is between assigning a direction to the universe
and making comparisons consistent around loops. This construction needs
the latter to identify a common frame. It also assumes that local records
already exist.

## Exchange histories

Take a finite undirected graph. An exchange has two ends. The alphabet is
blank, 0, 1. A pair (x,y) describes a slot holding x at one end and y at
the other. A carrier supplies y and takes away x. Reversing the exchange
supplies x and takes away y. This is the involution proved as `undo` in
[MeetingCell.lean](MeetingCell.lean).

1. Each vertex has a private slot with exactly one blank end and one bit
   end. Name its bit end the local direction. Either end may play that
   role. The private slot witnesses that there was a change.
2. Every edge has m additional slots seen by both vertices. Each vertex
   requires a bit on its chosen end of each shared slot. This is the local
   rule that all ports accept data in the direction of the private write.
   A shared slot undergoes one exchange. Both observers see the same exchange.
3. An edge specifies how to compare the two local names for the ends.
   It may match names or swap them. Initially take all comparisons to
   match. Give each admitted assignment of slot pairs equal weight.

A choice of local directions is recoverable uniquely from the private
slots. Counting directions as additional independent degrees of freedom
would give the wrong law if we allowed an ambiguous private slot.

For fixed directions each private slot has two choices. If neighbours
agree, each shared slot has two choices at the bit end and three at the
other. If they disagree, both ends must be bits. Hence the number of
assignments with those directions is

    2^|V| × (6^m)^(agreeing edges) × (4^m)^(disagreeing edges).

Replacing a shared slot by two private copies gives 36 choices for every
pair of directions. The preference for agreement disappears. The shared
constraint is doing the work.

## One equilibrium calculation

Code the directions as spins σ = ±1. Each undirected edge occurs once.
The count is proportional to exp(K Σ σᵤσᵥ), with no external field and

    exp(2K) = (6/4)^m,      K = (m/2) log(3/2).

This is the ferromagnetic Ising model. The coupling measures a ratio of
counts. It does not assign a physical temperature or energy to a record.
At every finite size a global flip preserves the law. For the infinite
lattice take the symmetric state from zero-field periodic boxes.
Agreement at separation x has probability (1 + ⟨σ₀σₓ⟩)/2.

| Shared slots per neighbour | Geometry | Limiting agreement at large separation |
|---:|---|---:|
| 2 | Chain | 50% |
| 2 | Square lattice | 50% |
| 1 | Cubic lattice | 50% |
| 2 | Cubic lattice | > 68.8% |

On the chain the correlation at distance L is (tanh K)^L = (5/13)^L
for m = 2. On the square lattice K = log(3/2) is below the exact
critical value ½ log(1 + √2). See [Cimasoni and Duminil-Copin, Example 1](https://arxiv.org/pdf/1209.0951#page=3).

For the one-slot cubic case tanh K = 1/5. In a finite free box the
high-temperature expansion writes a pair correlation as a ratio of sums
over edge sets. The numerator has odd degree at the two probes, the
denominator even degree everywhere. Remove a simple path joining the
probes in each numerator term. What remains has even degree. Dropping
the disjointness requirement bounds the ratio by the sum of (1/5)^L over
self-avoiding paths. After the first step there are at most five choices
per step. In each subsequent block of four, at least one of 5⁴ possible
non-backtracking continuations closes a square and is excluded. Thus
the tail decays geometrically in blocks, with ratio at most 624/625.
The same bound holds on large cubic tori. This is the classical
[self-avoiding-walk bound of Fisher, reviewed on pp. 2–3](https://arxiv.org/pdf/2611.31872#page=2).

For two slots, apply the original [Fröhlich–Simon–Spencer infrared bound,
Theorem 3.1 and p. 86](https://math.caltech.edu/SimonPapers/65.pdf#page=7)
with one spin component, three dimensions and T = 1/K in their units.
Their lattice integral I(3) = 0.5054620197… is one third of the expected
total visits to the origin by a simple cubic walk started there, including
the start. Their long-range correlation c obeys

    c ≥ 1 − I(3)/(2K).
    (1+c)/2 ≥ 1 − I(3)/(4 log(3/2)) > 0.688.

The last number is a lower bound on a limiting probability. It is neither
an estimate of the exact magnetisation nor a guarantee for every pair
in one realisation. A symmetric mixture can show persistent agreement
even when its one-site mean vanishes. No observer can use this fact alone
to name a preferred end of the universe.

## What happens without a common frame?

Write τₑ = 1 when the names are swapped across an edge, 0 otherwise.
An observer may exchange the names at its vertex provided every incident
comparison changes too. This leaves the count unchanged. A map r assigning
a flip to each vertex makes all comparisons match exactly when

    τᵤᵥ = rᵤ XOR rᵥ  on every edge.

Equivalently the XOR around every closed path is zero. To see sufficiency,
pick a reference vertex in each component and propagate labels along
paths. The loop condition makes this independent of the path. The two
choices of reference sign in a connected graph yield identical relative
comparisons. A triangle with just one swapped edge fails the test.

On an ordinary rectangular lattice box one can impose the condition
locally on elementary squares. Swapping adjacent steps along two axes
then preserves the transported label and backtracking cancels. On a
torus the winding loops need to be checked as well. For any consistent
field, transport to a common frame gives exactly the previous count.

**Control without loop consistency.** Count both options for each edge
comparison independently as part of the configurations. Summing them
out multiplies the count by 6^m + 4^m per edge regardless of the vertex
labels. All label patterns now have equal marginal probability. There
is also a test independent of arbitrary names. Compare the endpoints
along one fixed simple path by applying its edge comparisons in turn.
Conditional on any vertex labels, edge agreements are independent with
odds 6^m to 4^m. The expected product of their signs along the path is

    ((6^m − 4^m)/(6^m + 4^m))^L.

For two slots this is (5/13)^L even on the cubic lattice. There can be
many paths. This control makes no claim about an observer who combines
all paths, or about a comparison field sampled once and held fixed.

## What remains to explain

The [three-writer calculation](MEETING_CELL.md) singled out three
dimensions for persistent shared sites on independent lattice walks.
Here the graph already has a record at every vertex. The walks could
leave a very sparse set. Neither calculation supplies the connected
array of local records that the other would need for a combined model.

This is an equilibrium count of possible exchanges. It does not show
that a reversible evolution generates the uniform law, that a private
write appears spontaneously, or that the same direction persists over
many exchanges. Changing the alphabet to q data values and one blank
changes the odds per shared slot to (q+1)/q. The dimensional comparison
depends on that choice.

[SharedArrow.lean](SharedArrow.lean) checks the finite counts, reversal
and frame laws, reduction to Ising odds, unrestricted comparison sum,
transport identity and numerical implications. The infinite-lattice
theorems and integral bound are external inputs. [Finite tests](test_shared_arrow.py)
enumerate histories, compare a signed graph expansion with direct counts
and test controls. Run `sh atlas/check-shared-arrow.sh` and
`sh atlas/check-tests.sh -p test_shared_arrow.py`.
