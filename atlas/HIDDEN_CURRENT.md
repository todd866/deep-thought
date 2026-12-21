# Identical histories can hide different thermodynamic currents

Take the product sign from [FlowExchange](FLOW_EXCHANGE.md) at b = 1.
Its positive probability is 5/8. The following Markov dynamics are a
new model for the record. They are not derived from the flow.

At each tick keep the sign with probability one half, otherwise redraw it
from the same distribution. The visible process satisfies detailed balance.
Split each transition into two distinguishable routes. On a sign change
choose the route named by the departing sign with probability
exp(t)/(1+exp(t)), otherwise use the opposite route. Split stays equally.
Here t is a dimensionless bias. Time reversal preserves route identity.

The two routes sum to the same visible transition at every bias. Lean
proves equality of probabilities for every finite visible path given
the starting sign. This includes arbitrarily high temporal correlations.
But at stationarity the resolved entropy production per step in units
of Boltzmann's constant, defined by summing (F−R) log(F/R) over the
two routes with forward and reverse stationary fluxes F,R, is

    (15/64) t tanh(t/2).

At t = 0 it vanishes. At t = 10 it is about 2.344. Lean proves there
is no finite ceiling over unrestricted biases. A physical interpretation
requires local detailed balance and reservoirs or work sources that
supply the bias. The limit allows unlimited driving. For a direct
diagnostic count route identities on sign changes. The excess probability
of the departing route over the opposite one is tanh(t/2).

## A different question with a definite restoration cost

Store a sign product in n signs, uniform within each parity sector.
If its positive probability is q, the entropy deficit from uniformity
in nats is D(q) = q log(2q) + (1−q) log(2(1−q)), independent of n.
Flip each sign independently with probability e. The new positive
probability is q' = (1+(2q−1)(1−2e)^n)/2. The symmetry within sectors
survives because each fixed flip mask permutes or exchanges the sectors.

With degenerate endpoint energies, one bath, no retained side information
and no other consumed resources, the [isothermal free-energy bound](https://materias.df.uba.ar/f2bygba2015c1/files/2012/07/Nature-Physics-2015-Parrondo2.pdf#page=3)
gives minimum work at least kBT [D(q)−D(q')] to restore the distribution.
This is a work bound for a specified operation, not steady heat per tick.
For q = 5/8 and e = 1%, the dimensionless bound grows from 0.003640
at n = 3 to 0.031034 at n = 100 and tends to 0.031584. The record
protects one biased parity, not n independent bits. Lean verifies the
algebra and strict increase for 1/2 < q < 1 and 0 < e < 1/2.
The thermodynamic interpretation is an external assumption.

## What this suggests for helium

[Steady wakes](https://arxiv.org/abs/1709.10318) and
[decaying grid flows](https://journals.aps.org/prfluids/abstract/10.1103/PhysRevFluids.3.094601)
probe different observables and regimes. Matching fluctuation statistics
alone cannot identify hidden mechanisms. Compare independent measurements
of dissipation channels as well as velocity statistics. These finite
examples make no identification of the two routes with helium components.

Run atlas/check-hidden-current.sh for Lean and the axiom audit.
