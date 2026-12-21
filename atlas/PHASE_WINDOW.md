# How long does the distinction stay hidden?

Let V(t,z) be half the visible complex difference between the responses
to +1 and −1. Each request z is a unit phase. Execution occupies [0,1].
Assume V is jointly continuous, starts at 1, ends within ε of z for
every request, and has a uniform Lipschitz bound L in the time parameter.
This last condition bounds changes in the complex signal, including direction.

## A window for imperfect gates

For 0 ≤ ε ≤ 1 the [winding argument](PHASE_MARGIN.md) forces a zero
at some request and time c. Getting there takes at least 1/L and
returning takes at least (1−ε)/L. Hence L ≥ 2−ε. For 0 ≤ r ≤ 1−ε,
the entire interval [c−r/L,c+r/L] is available and |V| ≤ r throughout.

For example, at L = 4 and ε ≤ 1/2, one request spends at least a
quarter of the execution with at most half the initial visible separation.
If squared separation is conserved, at least 75% of it is hidden then.

## The endpoint cost of the fastest visible path

For exact rotations the minimum possible visible speed bound is 2.
The straight chord V = 1 + t(z−1) attains it. Adding a continuous
hidden amplitude √(1−|V|²) preserves total squared separation.

Every exact implementation at that bound has the same half-turn trace.
The endpoint distance is 2, exhausting the available travel. Lean proves

    V(t,−1) = 1−2t
    h(t)² = 4t(1−t)

where |V|² + h² = 1. Thus h vanishes initially and |h| exceeds Kt
at some positive t for every finite K. A finite speed bound on hidden
amplitude rules out attaining the visible optimum. The rigidity step
uses just the half-turn endpoints and speed bound. The winding argument
is needed for the general collision result with imperfect endpoints.

This is a constraint on parametrised paths. It gives no absolute
physical duration, energy cost or spacetime singularity.

Run `atlas/check-phase-window.sh` for [PhaseWindow.lean](PhaseWindow.lean).
