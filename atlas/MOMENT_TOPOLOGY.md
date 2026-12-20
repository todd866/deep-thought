# Which topology does a scalar trace preserve?

The [modified sensor](MOMENT_LENS.md) observes a zero-source cascade
starting anywhere in the infinite cube [−1,1]ᴺ. Fix the sensor parameter
L and any observation window (0,T) with T > 0.

[Lean](MomentTopology.lean) proves the trace map is a closed embedding
for the product topologies. Thus a sequence of traces converges pointwise
to the trace of a given state exactly when each fixed initial coordinate
converges to that state's corresponding coordinate. A scalar at each time
can encode an infinite-dimensional space because the trace itself is a
function.

## Finite questions admit robust finite observations

Choose a prefix length n and a desired error ε > 0. There exist finitely
many times in (0,T) and a tolerance δ > 0 that work for **all** allowed
initial states. If two traces differ by at most δ at those times, every
one of their first n initial coordinates differs by less than ε.

Consequently two candidate states fitting the same data to within δ/2
each agree to the requested accuracy on that prefix. For binary sites,
choosing ε = 1 forces identical signs. The result is existential. It gives
neither useful sampling times nor a practical lower bound for δ.

The proof uses compactness of the space of pairs of states. Each pair
already agrees within ε on the prefix or differs detectably at some time.
These open conditions admit a finite subcover. Taking a common positive
margin makes the schedule independent of the unknown state.

## No fixed precision covers all sites

States agreeing on their first n sites have readings differing by at most
(25/6) 25⁻ⁿ for **every** nonnegative time and every L. For example,
agreement through index 9 bounds the difference by 4.37 × 10⁻¹⁴, even
when all later amplitudes are opposite extremes. This follows from
one-way propagation and the geometric tail bound.

Hence arbitrarily close traces, even uniformly over the whole future,
can come from states separated by 2 in supremum distance. Finite precision
can resolve any fixed finite question of this form if chosen afterwards.
Fixing it beforehand leaves an unrestricted infinite tail below tolerance.

Run `sh atlas/check-moment-topology.sh` from the repository root.
