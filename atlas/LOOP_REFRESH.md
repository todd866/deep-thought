# A shared orientation without a chosen endpoint sign

Start with L independent fair binary phases on a ring and L independent
fair edge labels, independent of the phases. Split the ring into two paths.
The shared endpoints are random. There is no constraint on whether they
agree. The topology and the preference for local matching are supplied.

At each update choose an edge independently of the state. Redraw its label
to equal the XOR of the two endpoint phases with probability (1+r)/2,
where 0 ≤ r ≤ 1. Otherwise choose the opposite value. With the earlier
[thermal weights](THERMAL_DIRECTION.md), r=(M−1)/(M+1). Phases can remain
fixed. A simultaneous flip of a vertex phase and both incident labels also
preserves every local discrepancy. Independent mixtures of these changes
preserve the law. The heat bath redraw is stochastic and satisfies local
detailed balance. The later reversible transfer is a separate operation.

## The last previously untouched edge

Condition on any fixed update schedule, including repeated edges.
Each touched label contributes a factor determined by its
discrepancy, with the following precise convention. The factor is 1+r for
a match and 1−r otherwise. Untouched factors equal one. Redrawing again
replaces the factor because summing over the old label cancels its bias.

Averaging over the hidden phases gives this visible density relative to
the uniform law on labels x and y of the two paths,

    1 + a (−1)^(parity(x) + parity(y)).

Here a is zero until every edge has been touched and r^L thereafter.
The product over the full ring survives averaging because each phase
occurs twice. Every nonempty proper selection of edges leaves an unpaired
phase. Thus the probability that the two parities agree is (1+a)/2.
Neither path alone changes its distribution. Deleting any one label from
the joint snapshot gives independent fair bits, even after full coverage.

For random state-independent edge draws, average over schedules. With
uniform sampling with replacement the bias at step t is

    r^L × sum over j=0,…,L of (−1)^j choose(L,j) ((L−j)/L)^t.

This follows by inclusion-exclusion over missed edges. The onset is sharp
conditional on a schedule. It is gradual in an ensemble. Holding r below
one makes the final signal decay exponentially in L.

## Reading the two records

Feed each path of equal positive even length k into the [transfer](ORDER_TRANSFER.md).
Use its circular reply trace. Score a reading +1 for even message parity,
−1 for odd and zero for the exceptional equally spaced pulses. Any
compatible start gives the same score. Reversing the presentation negates
it. Hence the product is unchanged by reversing both and changes sign
when only one is reversed.

The raw product has a small background even before coupling. Each marginal
mean is −2^(−k) because the all-ones word scores zero. With N=2^(k−1)
words per parity, the signed numerator is

    ((N−1)^2 + N^2)(1+a) − 2N(N−1)(1−a) = 1+a(2N−1)^2.

Dividing by 4N² and subtracting the product of means gives

    covariance = a (1−2^(−k))².

This measures agreement relative to the two presentations across repeated
samples. It does not choose an absolute direction of time. The hidden
cycle is present initially. The correlation develops through local updates.

## Checks

[LoopRefresh.lean](LoopRefresh.lean) checks the density update, phase
summation, coverage criterion, splitting, deletion and local symmetries.
[RelativeDirection.lean](RelativeDirection.lean) proves rotation invariance,
reversal, the mixed-record density and signed numerator identity. The
random schedule average and normalised covariance are paper deductions.
Run `atlas/check-loop-refresh.sh` and `atlas/check-relative-direction.sh`.
Python tests in `test_loop_refresh.py` and `test_loop_gauge.py` check fixed
and random schedules, both orders of random phase moves, and paired traces.

## Scope of the orientation claim

The two source parities are individually fair. An individual **record**
can retain a directional clue from its fixed opening bit, as shown in
[Direction odds](DIRECTION_ODDS.md). Subtracting the background separates
this effect from the shared correlation. [Network closure](NETWORK_CLOSURE.md)
extends the snapshot criterion beyond a single ring.
