# A positive guarantee on every history costs at least 2m+1 states

Use the [late-question model](LATE_QUERY.md) with deterministic updates
and no entropy constraint. Change one quantifier. For every sequence
of input angles and every question j, require

    E_t[gⱼ(s,t) cos(Uⱼ+t)] ≥ (2/π) αⱼ,

averaging only the independent uniform test angle t. Let 0 < αⱼ < 1
and aⱼ = arccos(αⱼ)/π, measured in turns. The minimum peak state count
over m rounds satisfies

    ceil(∏ⱼ (m/aⱼ)) ≤ W_min ≤ ∏ⱼ ceil(m/aⱼ).

This is exact for one channel and whenever all ratios are integers.
For fixed dimension the ratio of the bounds is at most (1+1/(2m))^d.

At zero contrast, one constant answer needs one state. For a single
channel and any positive contrast up to cos(πm/(2m+1)), the exact cost
is 2m+1 states. The discontinuity comes from requiring a positive
correlation even on the worst input. It is a statement about this
readout model, with no inference about thermodynamic cost.

## Arcs for each state

For fixed state and question the expected response as a function of U
is a sinusoid of amplitude at most 2/π, since its value in any direction
is at most the mean absolute cosine. A positive target confines all
compatible phases to a closed arc of length at most aⱼ < 1/2.
This holds at every boundary between rounds by appending all-zero
inputs. Distinct histories at the same state then end at the same
terminal state without changing their phases.

Let rⱼ(s) be the span of the possible partial sums in this arc, using
supremum minus infimum in a real lift. All short lifts give identical
differences, since two differences in (−1/2,1/2) agreeing modulo one
are equal.

## What one transition must retain

Fix an old state s. Partition the fresh d-dimensional unit torus by
the resulting next state v. For each nonempty part Tᵥ, its projection
onto coordinate j fits a short arc by fixing one old history and
subtracting that phase from the arc of v. Call its span bⱼ(v).
The product boxes cover the torus, so some v satisfies

    ∏ⱼ bⱼ(v) ≥ 1/W.

This uses only finite box volumes. The parts need no regularity.
For each coordinate every possible old phase can be combined with
every fresh coordinate in that projection, since the update depends
on the past only through s. In the short lift at v, changing the old
phase while holding the input fixed preserves its real difference.
Changing the fresh coordinate with the old phase fixed does likewise.
Adding the two differences and taking suprema gives

    rⱼ(v) ≥ rⱼ(s) + bⱼ(v).

Correlations between coordinates do not invalidate this coordinatewise
claim. Tracking just the volume of the reachable phase set would
require additional justification for correlated sets.

## Accumulation and attainment

Follow such a large-box successor for m rounds. The potential
S = m Σⱼ rⱼ/aⱼ starts at zero and ends at most md. Some edge has
Σⱼ m bⱼ/aⱼ ≤ d. By arithmetic–geometric mean its product of these
normalised sides is at most one. Combining with the box volume gives
the lower bound, including when a whole fresh vector arrives at once.

For the upper bound use independent nearest-bin grids of size
wⱼ = ceil(m/aⱼ), adding indices modulo wⱼ after each scalar input.
Cumulative circular error is at most m/(2wⱼ) turns. The sign of the
cosine at the reconstructed phase plus t therefore achieves the
target. No additional memory is needed between scalar updates.

## Comparison with average guarantees

At δ = 1/m and b = 1/√m the [average result](RARE_READOUT.md)
requires order m^(5/4) states. Here a₁ is of order m^(−1/2) and
a₂ tends to half a turn, so the same two targets require order m^(5/2).
This doubles the leading bit count. Neither result requires recovering
the exact initial sequence.

[Lean](UniformHistory.lean) checks uniqueness of short differences,
addition of differences at a successor and the product bound along a
path given the span increments. The sinusoid, covering, construction
of lifts and passage to suprema remain analytic.
[Code](uniform_history.py) uses rational arc spans. [Tests](test_uniform_history.py)
exercise wraparound, rounding ties and the half-turn boundary.

[Fresh private randomness](PRIVATE_PHASE.md) changes the answer when
the guarantee averages over update draws for each fixed history.
