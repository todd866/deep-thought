# Two loops or a torus?

Suppose each reachable state can answer d different questions. In each
mode apply the [common future probes](BEHAVIOR_LOOP.md) and measure the
fraction of opposite answers between states. Compare the same finite set X
of states in every mode. Use the maximum disagreement across modes.

For example, let a state store two cyclic sums. The question selects one
register, adds a shared uniform offset and returns its half-circle sign.
For even grid sizes, each mode measures circular distance exactly in
half-turns. Both registers can range over eight values. The phases seen
in each mode cover the same eight labels in all three examples below.

| Joint state set | States | Persistent ranks in degrees 0, 1, 2 |
|---|---:|---|
| Equal registers only | 8 | 1, 1, 0 |
| At least one register zero | 15 | 1, 2, 0 |
| All pairs | 64 | 1, 2, 1 |

These are [computed](test_torus_probe.py) over the two-element field
between thresholds 0.26 and 0.42. Two independent cycles alone do not
distinguish the last two rows. The surviving degree-two class does.
The first two rows lack joint coverage and are controls, not instances
of the following guarantee.

## Recovery in every degree

Let labels φ(x) lie in the product of d circles of circumference two,
with maximum coordinate distance. Assume every torus point is within
δ of some label. Allow duplicate labels and any symmetric dissimilarity
on all pairs within ε of the corresponding product distance. For example,
the single-mode error bound applies to the maximum if it holds in every
mode on the same states. Neither strong individual responses nor uniform
one-coordinate marginals imply joint coverage.

Let Kᵣ be the clique complex joining states at dissimilarity at most r.
For nonnegative δ, ε, choose D, r, R satisfying

    δ < D,    2D + ε < r,    r + 2ε + D < R,    R + ε < 2/3.

Such a choice exists exactly when 3δ + 4ε < 2/3. Then the image of
Hₖ(Kᵣ) → Hₖ(Kᴿ) is isomorphic to Hₖ of the d-torus for every k.
With integer coefficients it is free of rank binomial(d,k), zero for
k > d. This is a statement about the map between scales. Either complex
on its own can have additional features.

**Projection.** On each simplex at scale R, lift each phase coordinate
relative to one vertex by the shortest signed increments. Around a
triangle their sum is a multiple of two of absolute value below two,
so it vanishes. All lifted pairs therefore differ by the shortest
increment. A different reference only translates the lifts by periods.
Take weighted means and reduce modulo two. This defines a continuous
projection P on Kᴿ agreeing on common faces. On Kᵣ every support vertex
lies within r+ε of the projected point.

**Section.** Give each x weight max(0,D−dist(p,φ(x))) at torus point p
and normalise by their sum. Finiteness and coverage give continuous
weights with positive denominator. Support labels lie within D of p,
so this defines S into Kᵣ. Write I for inclusion. Because 2D < 1 the
lifts near p agree with those defining P. Thus PIS is within D of p
and the shortest straight interpolation on the torus gives PIS ≃ id.

**Factorisation.** For a point of Kᵣ, combine its support with that of
its image under SPI. Every cross pair has label distance at most
r+ε+D and dissimilarity at most r+2ε+D. The union is a simplex in Kᴿ.
Straight interpolation in vertex weights therefore gives I ≃ ISPI.
On homology (IS)∗ is injective with left inverse P∗, and the second
identity identifies its image with that of I∗. This proves the claim.

## Finite checks and limits

For the full grid δ = 1/8. Flip one answer per state per mode among
256 evenly distributed offsets. Each pairwise disagreement changes by
at most 2/256. With D = 0.13, r = 0.28 and R = 0.45 the inequalities
hold, and the ranks remain (1,2,1). The test also changes the edge set
between scales and checks a cycle that becomes a boundary.

[Calculator](torus_probe.py) enumerates cliques through tetrahedra.
For a given degree it projects the larger boundary space onto coordinates
outside the smaller complex. The rank drop is the dimension of large
boundaries supported in the smaller complex. Those chains are cycles
there, so subtracting this drop from the smaller cycle dimension gives
the persistent rank. The code handles degrees zero through two.

[Lean](PhaseParity.lean) checks the lifted mean bound and image argument
given the two identities. The continuous topology proof is analytic.
The theorem does not deduce several independently accessible modes from
a single binary task, or infer the topology of an unobserved physical
substrate from the response complex.

[Late query theorem](LATE_QUERY.md) derives joint coverage from task demands and a path entropy budget.
