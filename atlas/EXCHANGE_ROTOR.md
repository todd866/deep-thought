# Two resetting memories can run a reversible program

Take the unchanged [two-layer exchange rule](EXCHANGE_PULSE.md). Each
observer can report a blank or a full neighbourhood. The signed number
of local writes minus resets stays between −1 and 1 over every interval.
Nevertheless **the order in which two observers see blanks can advance
a reversible program indefinitely**.

The exact graph condition for the current below is two edges with no
shared endpoint. The graph itself can be a tree. The relevant loop is
in the space of observations.

## The tick

Let Dᵤ(t) equal 1 if a slot incident to u is blank at layer t, and
0 otherwise. A vertex cannot have a blank at two consecutive layers.
Observe x = (Dᵤ,Dᵥ) and the next pair y. Count

    J(x,y) = x₁ y₂ − x₂ y₁.

The transition 10 → 01 contributes +1 and its reverse contributes −1.
All other allowed transitions contribute zero. Reversing either the
observer order or the traversal reverses the sign.

For comparison, a signed count on a single binary reading that changes
sign under reversal is necessarily an endpoint difference. Forward and
backward crossings cancel on every closed walk. Three visible states
are the minimum for a nonzero current of this kind. This restriction
is on antisymmetric functions of **two consecutive readings**. It says
nothing against using a longer history of a single binary sensor.

The bound follows from a four-state check. Put L(x) = x₁ − x₂. Then

    3 J(x,y) ≤ 1 + L(x) − L(y).

Equality occurs only on 00 → 10 → 01 → 00. Summing gives at most
floor((n+2)/3) net ticks over n updates, and at most floor(n/3) on
a closed path. Exchanging observers gives the opposite bound. The
maximum cycle rate is one tick per three updates. Every closed walk
achieving it repeats that triangle, up to the starting point. This is
a sharp bound for this current and the allowed transitions.

The distinction between endpoint differences and circulation around
cycles is standard. See [Wachtel, Vollmer and Altaner](https://arxiv.org/abs/1407.2065)
for related stochastic theory. The calculation here is deterministic
and involves no claim about entropy production.

## Exactly which graphs support the clock?

A nonzero tick requires a blank at one edge and a blank at another edge
in the next layer. If they shared an endpoint that observer would have
two consecutive blanks. Thus even a single tick requires disjoint edges.

Conversely, take disjoint edges i and j. Colour every vertex belonging
to any edge disjoint from i blue. Colour the rest red. Both ends of i
are red and both ends of j are blue. Each blue vertex has a blue
neighbour by construction. Each nonisolated red vertex either belongs
to i or has a neighbour on i. Thus each nonisolated vertex has a slot
of its own colour to witness its blank. Isolated vertices remain full.

For each edge use this periodic sequence, with · denoting a blank.

| Endpoints | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| Red, red | 0 | · | 1 | 1 | · | 0 |
| Blue, blue | 0 | 0 | · | 1 | 1 | · |
| Red, blue | 0 | 1 | 1 | 0 | 1 | 1 |
| Any active red and blue observers | 00 | 10 | 01 | 00 | 10 | 01 |

One can complement the data bits independently on any subset of edges.
The first two layers initialise the autonomous rule. The remaining
columns follow from its update, with no external phase input. The
construction works on arbitrary graphs with the indicated two edges.
It permits an observer pair at arbitrary locations. A physically local
readout needs adjacent observers or a specified way to carry signals.
On the four-vertex path the middle two observers are adjacent.

The full state cannot have period three on an orbit with a blank.
If a slot is blank at layer 0, its neighbours are full at layer 1.
The layer-2 bit there must equal the layer-1 bit by the unblocked
exchange rule. A three-periodic return would put the blank in the
middle of these same two bits, forcing them to be complements by the
blocked rule. Since the visible period is three, any finite microscopic
period is a multiple of three. Six is the smallest possible, and the
table achieves it.

## What actually advances?

Take any reversible program step P, meaning a permutation on a state
space. At each exchange examine the two layers already present. Apply
P on a positive tick, its inverse on a negative tick, and the identity
otherwise. This joint update is a permutation. Recover the old exchange
state first and undo exactly the action selected by its flag pair.
The coupling is one-way. The program cannot disturb the clock.

From **any phase** of the displayed orbit, after 3n updates the
program has applied P exactly n times. The opposite orbit runs it
backwards. This is a scheduling result. The program step and the
ability to implement it are supplied.

For a concrete memory take a head at integer position 0 on a two-lane
tape. Each program step swaps the two symbols at the head and advances
one place. The inverse retreats one place and swaps. After 3n updates
the head is at n and precisely the positions 0 through n−1 have had
their lanes exchanged. With source bits in one lane and blanks in the
other, this gives a readable prefix of n bits. Recrossing those positions
undoes the writes. The two lanes provide storage, and the initial
payloads provide the data. The clock alone never acquires extra states.
Without the head, the tape or another accumulating record, its phase
cannot distinguish different lap counts.

## What selects a direction?

For the four-vertex path with one slot on each edge, the 400 admissible
ordered pairs of layers split as follows for the middle two observers.

| Net current per cycle | Starting states |
|---|---:|
| +2 over six steps | 24 |
| −2 over six steps | 24 |
| Zero | 352 |

These are exact counts. The equal-weight ensemble has zero mean
current. Its nonzero sectors persist because the update is a permutation.
They are not attractors. No outside sign is needed in the update law,
but the initial orbit and observer ordering determine which sign is
called positive. The tape origin, distinguishable lanes and unlimited
supply of positions are additional assumptions. There is no derivation
here of an absolute future or a first clock from unordered states.

## Verification

[ExchangeRotor.lean](ExchangeRotor.lean) uses the actual [ExchangePulse](ExchangePulse.lean)
rule. Theorems cover the current bound, graph obstruction and colouring,
all edge histories, the three-step microscopic obstruction and the
composed program and tape result (`growing_record`). The direct
[finite checks](test_exchange_rotor.py) include all 400 path states,
the construction on every labelled simple graph on five vertices
admitting disjoint edges, and all 4,096 words of length six over the
pair alphabet. Run `sh atlas/check-exchange-rotor.sh` and
`sh atlas/check-tests.sh -p test_exchange_rotor.py`.
