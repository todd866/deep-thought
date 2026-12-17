# A single delayed bit stabilises a moving threshold

The [spherical gate](ECHO_DISCREPANCY.md) had unbounded count error.
Here is a section detector with two curved boundaries, using all three
oscillators. It needs one binary state in addition to the observed phases.
A smooth translation of one boundary preserves its length, the gate
area and topology, yet changes bounded error into unbounded error.

## The stabilising rule

At successive reference turns let x_j ∈ [0,1) advance by a modulo one,
3/20 ≤ a < 17/20. Pick arbitrary cuts c_j ∈ [1/20,3/20], even in response
to prior outputs. For j ≥ 1 register

    p_j = 1{c_j ≤ x_j < a+c_(j−1)}.

Let w_j indicate a wrap in the x coordinate and b_j = 1{x_j < c_j}.
Then exactly

    p_j = w_j + b_(j−1) − b_j,
    Σ_{j=1}^N p_j − Na = (x₀+b₀) − (x_N+b_N).

Indeed if the step wraps, x_j < a and x_(j−1) ≥ 1−a > c_(j−1).
If it does not, x_j ≥ a ≥ c_j and the upper inequality is exactly
x_(j−1) < c_(j−1). Thus a wrap can be held for one step and then
released. Two pending bits cannot overlap. The wrap is readable as
x_j < a, so only b_(j−1) needs carrying between observations once
the current threshold is supplied. Generating an adaptive sequence
of thresholds can itself require additional memory.

Since x_j+b_j ∈ [1/20,23/20), **the absolute count error is strictly
below 11/10 for every prefix**. [Lean](PhaseEcho.lean) proves the band
identity in lifted coordinates and the bound for arbitrary cut sequences
in `bandStep` and `bandCount`. This is bounded timing correction, not
storage of the cumulative count. The mechanism presupposes reference turns.

## An arbitrarily small loss of coordination

Use rates log 5, log 2, log 3 and section translation
T(x,y) = (x+a,y+b) modulo one, a = log 2/log 5, b = log 3/log 5.
Set f(y) = 0.1+0.05 cos(2πy) and c_j = f(y_j). In this autonomous case
the previous cut can be reconstructed from y_j alone. Perturb the gate to

    f(y) ≤ x < a + f(y−b−δ).

For every δ the two analytic boundary curves are disjoint. Each band
is a cylinder with the same area a and the same boundary lengths.
Linear rescaling of x between the graphs gives a smooth identification
of the closed bands. At δ = 0 the preceding bound holds. For **every
nonzero δ modulo one**, the absolute count error is unbounded on every
orbit, though its ratio to the number of turns tends to zero.

To see this, translate the lower graph by n iterates of T. Its mean
x coordinate in a lift is na+0.1. Coincidence modulo one with the lower
graph forces n = 0 by irrationality. Coincidence with the upper graph
forces n = 1, and then equality of the cosines forces δ = 0 modulo one.
Other intersections are finite for each n, since the difference is a
constant plus a first harmonic and only finitely many integer shifts
can matter. Thus when δ is nonzero a lower boundary point exists with
no other boundary hit on its orbit. The [isolated jump argument](ECHO_DISCREPANCY.md#a-boundary-point-without-a-partner-forces-drift)
applies verbatim. Both directions of the rotation are dense by unique
factorisation. This part is an analytical proof.

## What a finite record can miss

For any finite prefix avoiding the original upper graph, the smallest
distance to that threshold is positive. Every smaller perturbation in
sup norm preserves the entire prefix. Indeed the changed fraction in
the long run is the area between the two upper graphs, exactly
0.2 |sin(πδ)|/π by integrating the absolute cosine difference. Error
can be unbounded even when this fraction is arbitrarily small.

[Tests](test_echo_band.py) include exact rational endpoints and a
feedback-driven sequence. Starting from (0.313,0.217), numerical
iteration through 100,000 turns gives

| δ in turns | Bits differing from matched record | Peak absolute count error |
|---|---:|---:|
| 0 | 0 | 0.837 |
| 0.000000001 | 0 | 0.837 |
| 0.125 | 2,431 | 11.667 |

The finite runs illustrate the difference. Only the boundary argument
addresses unbounded horizons. This detector changes the section rule
from the persistence experiment. The curved boundary alone does not
explain loss of synchronisation. Its relation to the dynamics matters.

## A finite-record limit for every classifier

Give the observer only N successive bits. Choose a uniform starting
section phase under each hypothesis and equal odds of the matched or
shifted gate. Couple both records using the same starting point.
Translation preserves uniform area, so a union bound gives

    P(any bit differs) ≤ N · 0.2 |sin(πδ)|/π ≤ 0.2 N |δ|.

No independence of the bits is needed. On identical records any decision
rule gives the same answer under both hypotheses, so its success is at
most 1/2 + 0.1 N |δ|. Even revealing the common starting phase leaves
the bound intact. At N = 100,000 and δ = 10⁻⁹ this is 50.001%.
For every finite N the shift can be chosen small enough to bring this
bound arbitrarily close to chance despite the different long-run
behaviour. This is a uniform impossibility over unknown shifts.
For any particular fixed nonzero shift, disagreement has positive density.
