# A clock can reveal its age without teaching a finite reader

The [reversible sweep](SWEEP_CLOCK.md) emits a pulse at triangular
numbers 0, 1, 3, 6, 10, … . Block j consists of a pulse and j ordinary
ticks, starting at j = 0. Use just these two symbols as cues for the
[finite learning task](FAULT_CLOCK.md). The clock receives no feedback.

Two consecutive future pulses, at offsets a and b from the observer's
start, identify j = b−a−1 and thus the starting tick j(j+1)/2−a.
Nevertheless **no finite reader can make its error tend to zero under
both populations.** The [finite timestamp condition](FAULT_RETURN.md)
is necessary and insufficient. The successful six-state experiment
uses a different schedule with markers at multiple scales.

## Compressing long stretches of ordinary ticks

Use the two finite laws A and B₁ of [the stopping example](FAULT_STOP.md).
Include the current hidden label in the finite state. Reading a pulse or
an ordinary tick now applies one of two fixed stochastic matrices U or P,
using row vectors. As in [the stationary argument](FAULT_STATIONARY.md),
the two hypotheses have identical support on each symbol and on their
initial states. The display is a fixed function of the augmented state
under both hypotheses. Probabilities can differ. No stationarity of the clock
is assumed.

Write R for the support relation of P. In the finite monoid of relations
some positive k has R^k R^k = R^k. Indeed powers eventually repeat, so
take a multiple of the repeating period past the transient. The same k
works for both hypotheses. Write Q = P^k. Every positive power of Q has
the same support D. In particular every nonempty path in D has a direct
edge between its endpoints.

A bottom class of D is a strongly connected component with no outgoing
edges. Every state can reach one and each such class has every internal
edge including loops, by closure and the nonempty rows. Take η > 0
smaller than one and at most the smallest positive Q entry for either
hypothesis. For m ≥ 1 the endpoints of Q^m from x split as follows.

* Reaching any particular bottom state y accessible from x has probability
  at least η². Enter its class on the first step with probability ≥ η,
  stay there, and take the final step to y with probability ≥ η. For
  m = 1 use the direct edge.
* Total probability outside the bottom classes is at most (1−η)^m.
  At each step from outside, there is a direct edge into a bottom class.

## Grouping the pulse intervals

Sample immediately before pulse mk, grouping k whole blocks. The mth
group applies, in order for r = 0,…,k−1,

    U Q^m P^r.

In each factor allow only the bottom endpoints for Q^m, keeping the
other two transitions unrestricted. The support graph G of these paths
across a group is constant for m ≥ 1 and common to the two experiments.
Every row has an edge. Each edge has probability bounded below uniformly
in m by following one witness path, using the η² bound k times and
the positive minima of finitely many U and P^r entries. The probability
of a group transition outside G is at most k(1−η)^m by a union bound.
These exceptional probabilities sum to a finite number. Dropping all
small probabilities without this estimate would leave a gap.

## A shared obstruction

Choose a late group index M whose remaining exceptional probability
bounds sum to less than 1/2. Condition on reaching any one supported
state there, then following a fixed path in G to a bottom class C of G.
This finite event has positive probability under both hypotheses.
Convergence of error to zero would survive conditioning on it.

At every subsequent sampled time the probability of being in C is at
least 1/2 under either hypothesis. Indeed leaving requires an exceptional
transition. In experiment A some x in C has occupancy that does not
tend to zero. In B some y in C likewise has nonvanishing occupancy and
must display one if B is learnt. A fixed path in G from x to y gives a
uniformly positive probability of reaching y after a fixed number of
groups from x. Thus A makes errors with nonvanishing probability along
a subsequence, a contradiction.

The state may include a finite deterministic processor of the pulses,
such as the toggled bit and cyclic label of the sweep. Exposing the
unbounded counters directly, consulting a clock index, or allowing the
reader to steer the sweep would be different experiments.

## Checks

[Lean](SweepReader.lean) checks the idempotent power lemma for finite
monoids, retained mass under summable leakage, persistent occupancy
and the final contradiction. [Audit](check-sweep-reader.sh). The matrix
and graph reductions above are paper arguments. [Tests](test_sweep_reader.py)
exercise finite support relations and timestamp decoding.
