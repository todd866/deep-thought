# Recovering one loop from future answers

Consider the [phase decoder](PHASE_DECODER.md) under its full assumptions.
At a fixed step i ≤ m, start the controller from a reachable state s and
supply independent uniform future angles through the final answer. Write
Gₛ for that sign and V for the sum of the supplied angles. Compare states
using the **same** future input in both runs.

    d(s,t) = Pr(Gₛ ≠ Gₜ),     z(s) = (π/2) E[Gₛ exp(−i V)].

The second expression equals the backwards decoder by iterated integration.
It selects states using responses and the known probe angles. No original
state labels or knowledge of the transition matrices are required. The
distances themselves use only the paired answers. Access to a common
continuation from each state is an assumption of this experiment.

Keep states with |z| ≥ 1−η. Join pairs with d ≤ r and fill every clique
as a simplex. Under the quantitative conditions below the resulting
complex is connected, has fundamental group ℤ and first integral homology
ℤ. The same generator persists under inclusion throughout the indicated
range of r. This statement concerns the selected response complex.
It does not assert that the bare machine graph is a circle.

## From responses to distances

Write φₛ = arg z(s). The ideal sign is sign cos(V+φₛ). If its disagreement
with Gₛ has probability p, then

    1−|z(s)| = π E[|cos(V+φₛ)| 1{disagreement}]
             ≥ 2[1−cos(πp/2)].

Indeed V is uniform. At fixed p the least costly disagreement occupies
the arcs closest to the two cosine zeros, even when the sign depends on
the entire suffix. Integrating over those arcs gives the bound.
Thus p ≤ (2/π) arccos(1−η/2). Two ideal signs disagree with probability
equal to their shorter angular separation divided by π. On the circle
of circumference two this is geodesic distance. Consequently

    |d(s,t) − dist(φₛ/π,φₜ/π)| ≤ ε = (4/π) arccos(1−η/2).

Any additional uniform error in measured distances can be added to ε.
A sampled selection step also needs a bound on the true strengths and
coverage of the retained states. The empirical scores alone do not certify
them.

## Why exactly one loop survives

Let Δ be the covering radius of the retained phase labels in half-turns.
The following argument works for any symmetric distances within ε of
those circle distances, even with duplicate labels. Suppose

    3ε + 2Δ < r < 2/3 − ε.

1. Order by phase, breaking ties consistently. Neighbouring gaps are at
   most 2Δ, so the cyclic polygon exists and connects all vertices. Every edge has a unique shorter
   arc of length at most r+ε. Give it the corresponding signed increment.
2. The three signed increments around any filled triangle sum to a multiple
   of two of absolute value strictly below two. Hence winding, half the
   signed sum around a closed path, is invariant under triangle moves and
   backtracking. The cyclic polygon has winding one.
3. Every edge with arc length at most r−ε can be replaced by its ordered
   neighbour path. All intervening vertices and endpoints form a clique.
   For equal phases use the linear order within that tied group.
4. For a longer edge of length l, a sample within Δ of its midpoint is
   strictly inside its shorter arc. Both subarcs have length at most
   (r+ε)/2 + Δ < r−ε. The original edge and the two new edges bound a
   triangle. Apply step 3 to both.

Every edge loop is therefore homotopic to a walk on the polygon. Cancelling
backtracks leaves a power of the polygon, and winding distinguishes those
powers. This proves the fundamental group statement by edge paths.
Abelianisation gives first homology. The same polygon and increments
work for every threshold in the interval. Higher homology is not claimed.

## Why coverage follows in the streaming limit

Fix any closed threshold interval inside (0,2/3). First choose a fixed
small positive η giving enough room in the displayed inequalities. The
decoder theorem gives, conditional on the active class, uniformly small
tracking error with high probability for every position j+1 through m.
The true phase at each such position has law uniformly close in total
variation to Haar under that conditioning. For any fixed small arc the
chance of landing inside it therefore exceeds the chance of tracking
failure for sufficiently large m. On success the state passes the strength
filter and its direction is close to that arc. A finite arc cover shows
Δ tends to zero uniformly over those positions. Thus the loop conclusion
holds throughout the chosen threshold interval for sufficiently long
streams. This is a distributional inference about reachable states, not
a claim that any one trajectory visits every state.

## A finite-probe certificate

Fix N candidate states before collecting M independent uniform common
suffixes at one step. Set K = 2N + N(N−1)/2 and
t = √(2 ln(2K/β)/M) for failure probability β. Apply the bounded-mean
Hoeffding inequality to each real and imaginary component before scaling
(range length two) and each pairwise mismatch (range length one).
A union bound gives simultaneous errors at most b = πt/√2 in complex
coefficient magnitude of the difference and t/2 in distance. Sharing
the probes across states does not require independence between estimates.

Filter by empirical strength. If the least retained strength s exceeds b,
true strength is at least s−b. A disk of radius b around the empirical
coefficient subtends half-angle at most arcsin(b/s). Thus use η = 1−s+b
and bound Δ by half the largest empirical phase gap in half-turns plus
arcsin(b/s)/π. Add t/2 to ε. The resulting open interval, if nonempty,
certifies both the empirical and population complexes on these same
selected vertices with simultaneous coverage at least 1−β. This is an
unconditional error guarantee for the procedure, not a posterior
probability conditional on obtaining an interval. The function
`probe_window` returns None when the sufficient conditions fail.
The test uses synthetic coefficient inputs to check the formula.
Deterministic quadrature grids are outside this sampling guarantee.

## Controls

For even W in the [modular reader](STREAM_READER.md), an independent
uniform last digit shifts all active labels together. The disagreement
probabilities are exactly circular distances in half-turns. Shuffling
labels has no effect. A constant negative responder has distance 1/2
from every active label. Including it at r ≥ 1/2 makes the complex a cone,
destroying the loop. It has z = 0. This is why an unfiltered conclusion
would fail. Six equally spaced vertices also lose their first homology
at r = 2/3, so the upper endpoint cannot be included in general.

[Code](behavior_loop.py) computes empirical strengths, disagreement and
the first two Betti numbers over the two-element field. [Tests](test_behavior_loop.py)
cover the 44- and 64-state machines, scrambled and corrupted responses,
duplicates, perturbations, the cone and the endpoint. [Lean](PhaseParity.lean)
checks midpoint inequalities and triangle winding. The topology and
asymptotic arguments remain analytic.

[Joint modes](TORUS_PROBE.md) distinguish a torus from two loops meeting at a point via persistent second homology.
