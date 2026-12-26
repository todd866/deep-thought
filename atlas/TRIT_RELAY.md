# Four one-bit links replace long private cycles

In the [gap model](GAP_LABELS.md), five ternary displays have exactly enough joint labels to distinguish 243 possible intervals. Independent components need at least 363 local states in total. Allow communication and five cells with three states each suffice. That is 15 local states in total and 243 joint configurations. Wires, archive, and the shared update schedule are outside the state count.

## The construction

Update all cells simultaneously using their old values. The first adds one modulo three. Each subsequent cell receives one bit saying whether its left neighbour is at 2.

| Received bit | Local action |
|---|---|
| True | Add one modulo three |
| False | Exchange 0 and 2, leaving 1 fixed |

Each local action is a permutation. To undo a step, recover the first cell, then use its recovered value to undo the second, and proceed along the chain. No cell needs a separate persistent carry register.

[Lean](TritRelay.lean) verifies that the all-zero state returns after 243 steps and does not return after 81. Since the minimal period divides 3⁵ this gives an exact period of 243, covering the entire state space. For every preceding move count t the map from d = 0,…,242 to the configuration after t+2d+1 moves is bijective. This checks the actual interval-decoding task. The same rule was tested through nine cells. The explicit decoder proof here is specific to five. See [the arbitrary-depth induction and sampling bound](TRIT_INDUCTION.md) for the general relay and its published source.

## Why connectivity alone is insufficient

Call a group of cells closed if their present values determine their next values. On a cycle of length 3ᵏ visiting every ternary configuration, every pair of closed groups must be nested.

By [Prime Folds](PrimeFolds.lean), a closed view of a cycle identifies times modulo a divisor of its length. All divisors of 3ᵏ are ordered by divisibility. Knowing one view must therefore determine the other. Since all configurations occur, a view can determine another only if it contains all of the other's coordinates. [ClockChain.lean](ClockChain.lean) proves this nesting implication. It applies to any such full cycle, independently of our choice of local rule.

Draw an edge from i to j if changing only i can change j's next value, omitting self-edges. The ancestors of any cell, including itself, form a closed group. Nesting means that for every pair of cells one can reach the other. Consequently the undirected graph is connected, requiring at least k−1 links. With exactly k−1 links the graph is an oriented tree. At any vertex two incoming branches or two outgoing branches would have incomparable neighbours. Hence the tree is a directed path. This graph consequence is a paper argument. The tests enumerate all five-cell graphs with at most four links. Only the 120 labelled directed paths pass the nesting test. The rule above attains that minimum and uses just one binary distinction per link per move.

## Why the assumptions matter

The result requires a full cycle over independent ternary coordinates, fixed deterministic simultaneous updates and no extra hidden state. A product of a 3-cycle and a 5-cycle can visit all 15 states with no communication, because its component periods are coprime. Hidden state also changes what qualifies as a closed view. The earlier 363-state bound applies to independent processors with private memory.

This example trades local storage for communication. It does not compare heat dissipation, speed or the cost of maintaining synchrony. The sequence of updates is still supplied.

## Checks

Run `atlas/check-clock-chain.sh`, `atlas/check-trit-relay.sh` and `python3 -B atlas/test_trit_relay.py`. The [tests](test_trit_relay.py) also cut each link and search all 216 rules where the preceding ternary value selects one of six permutations of the local trit, using the same rule at every link. Eighteen survive through depth nine. This wider search allows a ternary control. The displayed construction uses a binary control.
