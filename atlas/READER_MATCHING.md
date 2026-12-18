# No balanced local binary reader beats the cosine slope envelope

Let each of n ≥ 2 angles have its own measurable sign function with equal
positive and negative arc lengths. Let S be their product, a = π/2 and E
normalised Haar average on the flat torus. The [cosine bound](PHASE_BUDGET.md)
holds without knowing anything else about the readers.

For every L-Lipschitz probability density ρ with |ρ−1| ≤ B < 1,

    |E[ρ S]| ≤ E min(B,L minᵢ Uᵢ),     Uᵢ independent uniform on [0,a].

The right side equals the explicit envelope F there. Cosine signs attain
it with the clipped distance construction. Thus the joint optimisation over
all readers and densities has the same answer. A particular reader can
perform worse. The bound also applies without uniform proper marginals,
though interpreting it as the earlier parity noise model requires those
marginals or the corresponding output independence.

## Pairing one reader

Start with 2N equal cells, N of each sign. Repeatedly remove any adjacent
opposite pair in the remaining circular order. Balance guarantees a move.
Draw chords between paired cell centres. They cannot cross, since a chord
was adjacent when removed. Cell centres on either side are matched internally.

Measure length d by the shorter number of cell steps. It is odd since the
interior cells pair up. If any chord has d ≥ 2k+1, each side contains at
least k pairs. Keep the long chord fixed. On each side remove an innermost
remaining chord of the given matching in the linear order on that side.
Such a chord exists by noncrossing and has adjacent surviving endpoints.
Its original span is one plus twice the number of enclosed earlier pairs.
Thus the first k on each side span at most 2k−1 steps each.
There are at least 2k short chords. In zero-based increasing order,
dⱼ ≤ 2 floor(j/2)+1 ≤ j+1.

Pair points by translating between matched cells with the same offset.
This is a measure-preserving sign-flipping involution. Its half-distance
has the law dⱼ a/N for uniform j. Couple j with U uniform in its j-th
quantile interval of [0,a]. The half-distance is at most U+a/N.

One can even remove the mesh error at finite N. Reverse the offset inside
each matched cell. Conditional on d, the point distance in cell steps is
uniform on [d−1,d+1], folded back at N. The semicircle matching has two
copies of each odd d below N and one copy of N if N is odd. Its mixture
is uniform on [0,N]. The ordered dⱼ bound couples every matching below
this one, since the bins for successive odd d have disjoint interiors in
increasing order even after the last fold.

## Pairing the torus

Use the reflected-offset pairings independently. Move only the coordinate
with the smallest half-distance, breaking ties by index. The distances
are unchanged by that move, so this too is a measure-preserving involution.
It flips S. Pairing the density values and using the cap and slope gives
the stated bound by coordinatewise domination. For measurable readers,
approximate each positive set in measure by equal-grid cells, then correct
the count to N positives. The correction adds at most the original error
since the target has half measure. Products converge in L¹ and a bounded
density passes to the limit. This proof allows arbitrarily many sign changes.

## A universal quadratic gradient requirement

For smooth ρ, even without a prescribed contrast cap,

    E ||∇ρ||² ≥ (n+1)(n+2) |E[ρ S]|² / (3a²).

For the grid pairings let D₁,D₂ be the two smallest half-distances.
Write P for the shortest path to the paired point and i for its moving
coordinate. Pairing and Cauchy–Schwarz with weight D₂ give

    |E[ρ S]|² ≤ (1/4) E[2D₁ D₂] E[∫_P |∂ᵢρ|² ds / D₂].

Fix the other coordinates and let b be their smallest half-distance.
On slices where i wins, D₂ = b and the path length is at most 2b.
Fix a point on the circle and consider paths crossing its interior.
The reflected-offset rule makes all point chords noncrossing. Chords
between different cell pairs inherit the circular order of the cells,
and those between the same two cells reverse order within the pair.
Unwrap the paths around the fixed point. Each has length at most π,
and endpoints of two overlapping, non-nested intervals would alternate
around the circle, contradicting noncrossing. Thus these paths are nested.
Their union has length at most 2b, even if no largest interval exists.
Paths ending at the fixed point contribute a null set of starting angles.
This bounds the length of the possible starting set by 2b. Integration
in the starting angle cancels the denominator b and gives at most twice
the normalised integral of |∂ᵢρ|². Sum over i. Zero distances occur only
on null sets. Using only the distance to the fixed point would give 4b
and a factor of two weaker bound.

By independent coupling E[D₁ D₂] is at most the corresponding uniform
order-statistic moment 3a²/((n+1)(n+2)). Indeed conditional on the second
value the first is uniform below it, and the second has density
n(n−1)t(1−t/a)^(n−2)/a². This proves the bound, which passes to measurable
readers as before. The constant is weaker than for cosine signs alone.
The quadratic order is sharp by the smooth product example.

[Lean](PhaseParity.lean) checks the counting and quantile implications
given the two short-chord sets. The noncrossing and integration arguments
are analytic. [Tests](test_reader_matching.py) exhaust all 17,576 balanced
words through 16 cells under one deterministic matching rule and check
semicircle equality through 98 cells.

[Adaptive and joint access](JOINT_READER.md) separates one balanced bit per coordinate from interactive local and collective measurements.
