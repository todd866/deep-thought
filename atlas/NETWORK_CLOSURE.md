# Which local updates become visible together?

The [single ring](LOOP_REFRESH.md) needed every edge. In a general network
the first change in the visible distribution occurs when the updated
channels contain a nonempty collection that touches each hidden phase an
even number of times. Channels with zero bias do not count. The condition
also works when a channel reads three or more phases.

Take a square with a bridge to a fifth vertex. Refreshing the bridge and
three sides leaves every joint snapshot uniform. Refreshing the fourth
side reveals a four-way dependence. Adding a diagonal supplies **two**
triangle terms at once. Their parity constraints are related because
the shared diagonal cancels in their product. The bridge still contributes
no term. An observer can miss the bridge without losing any correlation.

## Assumptions and calculation

Independent fair hidden signs s_v feed binary readings x_e represented as
signs. Reading e sees a set I(e) of phases. Conditional on the phases, the
readings are independent with mean r_e times the product of their incident
signs. Use rational biases between −1 and 1. For independent redraws at
fixed phases with a state-independent schedule, unrefreshed labels start
fair, and only the last bias of a refreshed channel matters.

Relative to independent fair readings on A, the density is

    sum over closed T ⊆ A of the product over e in T of r_e x_e.

Here closed means even incidence at every vertex. The empty term is one.
Expanding the conditional product and averaging over phases kills every
odd incidence. Choosing each reading with the sign of its bias makes
every surviving term nonnegative simultaneously. This assignment maximises
the density, so overlapping terms cannot hide a change on every assignment.

For B ⊆ A, the density on A equals that on B extended by independent fair
readings **exactly when** every active closed subset of A is contained in B.
A minimal nonempty active closed set therefore has uniform proper subsets.
Its only nonconstant term has magnitude equal to the product of the
absolute biases. This distinguishes mathematical detectability from
practical signal strength, which can be tiny.

In binary linear algebra the closed sets form the kernel of the incidence
matrix over the two-element field. For ordinary graphs this is the cycle
space. This is an application of established parity algebra to the
programme's registration model. The result concerns ensembles of single
snapshots. It assumes the network, independent phases and channel rule.
It does not prove that the network forms itself or that an observer can
infer the elapsed time from a single observation.

[Lean](NetworkClosure.lean) proves the expansion, maximum and both
directions of the uniformity and extension criteria. Run
`atlas/check-network-closure.sh` and `python3 -B atlas/test_network_closure.py`.
The tests compare direct phase sums on every observation subset with the
expansion, including opposite biases, overlapping loops, duplicate supports,
a bridge and three-phase channels.
