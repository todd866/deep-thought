# Distant memories can agree and then reverse

Remove the private markers from [shared exchange histories](SHARED_ARROW.md).
An observer can now see a write, a reset or neither. On the cubic lattice
with two shared slots per neighbour, the distant agreement bound survives
when both readings have a direction. Delay one observer by one update
and opposite directions win with probability above 63.3% among decided
pairs. A single observer's next reading
has correlation at most −½ with its current reading whenever the variance
is positive. The same reversible dynamics can implement a NOR gate.

The two questions separate cleanly. Which observers agree across space?
How long can that agreement point the same way as the memory is reused?

## A memory with no private markers

Use a finite simple graph with m slots per edge. A layer assigns blank,
0 or 1 to each slot. For a vertex v put Dᵥ(x) = 1 if any incident slot
is blank in layer x, and 0 otherwise. A pair of layers (x,y) is allowed
when Dᵥ(x)Dᵥ(y) = 0 for every v. In other words, locally at least one
side of the exchange has all its data. The ends are compared consistently
throughout the graph. No private slot or hidden orientation label is used.

    Sᵥ(x,y) = Dᵥ(x) − Dᵥ(y).

Score a completed write +1, a reset −1 and two full sides 0. Data bits
can change even in the last case. Count each allowed pair once. Choosing
a sign at an undecided vertex would count that history twice.

## Where the spatial agreement comes from

An edge is active if there is a blank on one side. There are 4^m quiet
edge assignments and 2^m(3^m − 2^m) = 6^m − 4^m active assignments
for each sign. Incident active edges must have the same sign. Every
connected component of active edges therefore chooses one independent
fair sign. This is the [Widom–Rowlinson model](https://tetali.math.gatech.edu/PUBLIS/WidomRowlinson-CCPT.pdf)
on the line graph, where the vertices represent edges of the original
graph. The activity of either nonzero sign is r = (3/2)^m − 1.

For an active edge set A, let k(A) count all components including isolated
vertices, and let i(A) count the isolated vertices. The weight is

    r^|A| 2^(k(A) − i(A)).

For distinct vertices u,v the average product of their readings is
exactly the probability of a connection by active edges. Different
components have independent signs, and isolated vertices read zero.

There is a useful comparison with the previous model. Expanding the
product of normalised Ising edge weights 1 + r·1{the two signs agree}
gives the ordinary random-cluster weight r^|A| 2^k(A). Each active
edge enforces equality and each component can be assigned either sign. Its connectivity equals the Ising
two-point function by the same independent-sign argument.

Removing the extra choices multiplies this law by 2^(−i(A)) before
normalisation. This factor increases when edges are added. So does the
event u ↔ v. By [Grimmett's positive association theorem, 3.8](https://www.statslab.cam.ac.uk/~grg1000/books/rcm1-1.pdf#page=49)
for the ordinary random-cluster law μ at q = 2,

    Eμ[1{u ↔ v} 2^(−i)] / Eμ[2^(−i)] ≥ μ(u ↔ v).

This argument uses positive association only before reweighting. On
a two-edge path the new weights are 1, 2r, 2r, 2r² in order of
increasing occupancy. The two occupation indicators are negatively
correlated for r > 0. Applying the theorem to the new law would fail.

### Consequence on the cubic lattice

Take m = 2 and finite periodic cubic boxes. The comparison is on the
same graph at each size. First take any subsequential local limit of
the joint laws of the pairs and their reference Ising systems. Products
of two readings depend on only finitely many slots, so the inequality
passes to the limit at every fixed separation. Then take the liminf
at large separation. The [infrared bound of Fröhlich, Simon and Spencer,
Theorem 3.1](https://math.caltech.edu/SimonPapers/65.pdf#page=7), in the
[normalisation used here](SHARED_ARROW.md), gives

    liminf E[Sᵤ Sᵥ] ≥ 1 − I(3)/(2 log(3/2)) > 0.376.

This bound includes undecided readings. Let p be the probability that
both vertices give a nonzero reading. Then p ≥ E[Sᵤ Sᵥ] and

    P(agree | both nonzero) = ½ + E[Sᵤ Sᵥ]/(2p).

The limiting lower bound on this conditional probability exceeds
68.8%. We have not transferred the old square-lattice disordered result.
A lower bound on connectivity cannot do that. We also make no assertion
of uniqueness for the new infinite-volume measure.

There is also a lower bound on how often an observer gives a direction.
For m = 2 we have r = 5/4. Conditional on all other edges, opening an
edge in the ordinary random-cluster model has odds r if the endpoints
are already connected and r/2 otherwise. Thus the probability of closing
it is at most 8/13 under any partial conditioning on the other edges.
Expose the six edges at a cubic site in turn. The probability all six
are closed is at most ε = (8/13)^6 < 0.0544. The event of having any
active incident edge is increasing, so the comparison above transfers
this lower bound on availability to the new law. Each vertex reads
nonzero more than 94.5% of the time in the ensemble. Both are decided
with probability at least 1 − 2ε, even at different update indices
under a stationary evolution. These are ensemble frequencies, with no
ergodicity assumption on individual trajectories.

## Repeat the exchanges with no reset apparatus

Use two layers as the entire state. Send (x,y) to (y,z). To determine
each new slot, inspect the two endpoints of that slot in y.

- If either endpoint has a blank anywhere, flip the old bit in x. The
  local constraint guarantees that this old slot contains a bit.
- Otherwise swap the symbols blank and y's bit in the old slot, leaving
  the other bit fixed.

At fixed y each instruction is an involution on the old symbols. A
blank in y forces every adjacent new slot to carry a bit. Thus the pair
stays allowed, and applying the same rule to (z,y) gives (y,x). On every
finite graph this permutation preserves the uniform law on admitted
pairs. It does not sample all possible sequences of pairs. Even one slot
has separate cycles. One layer sequence is 0, 0, blank, 1, 1, blank
repeating. Another alternates 0 and 1 with no writes at all.

When a target contains the same bit in x and y, it becomes blank in z
exactly when neither endpoint sees a blank in y. This computes NOR on
the two endpoint defect flags. On a path of three edges the outside
edges supply independently selectable inputs. The middle edge carries
the output. No claim of general circuit composition is needed.

## What the next few readings must do

For a fixed vertex abbreviate its defect flag by Dₜ and its reading by
Sₜ = Dₜ − Dₜ₊₁. The sum over any interval is in {−1,0,1}, even for an
infinite graph and without a probability law. For a stationary history
write ρ = E[Dₜ]. Consecutive flags cannot both be 1, hence

    E[Sₜ] = 0,   E[Sₜ²] = 2ρ,
    E[Sₜ Sₜ₊₁] = −ρ − E[Dₜ Dₜ₊₂].

For positive variance the lag-one correlation is in [−1,−½]. Both
endpoints occur among allowed stationary histories, by taking uniform
phases of the repeating defect patterns 10 and 100 respectively. This
identity uses stationarity and the local constraint alone.

### A sign change at a distance in one update

The cubic estimate yields an immediate reversal. If two consecutive
readings at v are both nonzero, they have opposite signs. In every case

    |Sᵥ(t) + Sᵥ(t+1)| ≤ (1 − Sᵥ(t)²) + (1 − Sᵥ(t+1)²).

Multiply by the magnitude of the other observer's reading, at most one.
Averaging with stationarity gives

    |E[Sᵤ(t) Sᵥ(t)] + E[Sᵤ(t) Sᵥ(t+1)]| ≤ 2ε.

For sufficiently distant observers the simultaneous mean product exceeds
0.376. The delayed product is therefore below 2ε − 0.376 < −0.267.
Conditioned on two nonzero readings the probability of opposite signs
exceeds (1 + 0.267)/2 = 0.6335. The order of limits is as above. Each
fixed finite update of the explicit dynamics depends on only finitely
many nearby slots, so these statements pass to the same local limit.

### A bound without the availability estimate

For two observers let Cₖ be the average of E[Sᵤ(0) Sᵥ(k)] and
E[Sᵥ(0) Sᵤ(k)]. The product of their two five-reading sums is at most
one on every history. Expanding and using stationarity gives

    5 C₀ + 8 C₁ + 6 C₂ + 4 C₃ + 2 C₄ ≤ 1.

So **if C₀ > 0.376 then some Cₖ < −0.044 for 1 ≤ k ≤ 4**. The lag
can depend on the pair. In the reversible uniform ensemble the two
orders have equal expectations because reversing the layers reverses
both signs. These are mean products, with zero for an undecided reading.
Only the local lag-one result above uses normalisation by variance.

This is a constraint on a proposed physical mechanism. Sharing memory
can align local writes, while reuse forces compensation. An indefinitely
growing signed record would need to evade the bounded difference law,
for instance by accumulating writes across new sites. The construction
assumes a two-layer state, a rule for neighbouring layers and an invariant
ensemble. It does not derive an initial condition, a preferred orientation,
a thermodynamic cost or the passage of time.

## Scope of verification

[Lean](ExchangePulse.lean) checks the reversible update, NOR condition,
bounded sum, stationary identities for finite permutations, one-update
and five-reading bounds, slot counts and the monotone comparison given positive association.
The component expansion, application of the published theorems and limit
argument are mathematical derivations outside Lean.
[Exact finite tests](test_exchange_pulse.py) enumerate allowed pairs on
small graphs, check both sign laws and verify reversibility and correlations.
Run `sh atlas/check-exchange-pulse.sh` and
`sh atlas/check-tests.sh -p test_exchange_pulse.py`.
