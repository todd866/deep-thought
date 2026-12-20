# A hole with an exact lifetime in the window model

Place two labelled points on each of q axes, at ±a times the corresponding
unit vector. Assume q ≥ 2 and a > 0. A face is any subset that fits in
one translated half-open box of side 2d. This complex records which
labels can occur together. Its topology depends on the resolution d.

| Window radius | Admissible faces | What happens to the cycle |
| --- | --- | --- |
| 0 < d ≤ a/2 | Empty set and singletons | Its facets are absent |
| a/2 < d ≤ a | All subsets avoiding opposite pairs | Closed with no filling |
| a < d | Every subset | An explicit filling exists |

[PhaseSphere.lean](PhaseSphere.lean) proves this exact interval for the
same cycle at every resolution. The inclusion maps preserve its representative
throughout the middle interval. Fixing d and moving the poles from ±d to
±(d−δ) instead fills the hole for every 0 < δ < d. All points stay distinct.

## The topological witness

Choose one pole on each axis in every possible way. Add the resulting
(q−1)-dimensional simplices modulo two. For q = 2 the sum is the four
edges of a square. For q = 3 it is the eight triangular faces of an
octahedron. In general this is the boundary complex of a cross-polytope.

Every ridge has two completions, so the boundary cancels. To see why
the cycle cannot be filled in the middle interval, take the facet made
of the negative poles. Every larger simplex containing it would have
to use an opposite pair. No such simplex fits. Once all subsets fit,
adjoining one fixed pole to every facet missing it gives a filling.

[PhaseChain.lean](PhaseChain.lean) implements augmented simplicial chains
over the two-element field as coefficient functions on finite subsets.
It verifies that applying the boundary twice gives zero and proves the
cone identity. The sphere theorem checks support, degree, cancellation,
nonexistence of a filling and then a specific filling. It uses this
direct chain computation without a library identification of the
geometric realisation with a sphere.

## Information and topology

In the middle interval each axis offers three choices, neither pole or
one of the two. Once the hole fills both poles can also be selected.
This gives 3^q and 4^q admissible groups respectively. For q = 2 the
minimum fixed-length record is **four bits in both cases**, although
one complex contains an unfilled loop and the other fills it.
This count follows directly from the face descriptions. The Lean
lifetime proof does not depend on a count or a probability distribution.

The hole belongs to the complex of admissible groups. The example
does not assert a hole in spacetime or a singularity of a physical field.

Run `sh atlas/check-phase-chain.sh`, `sh atlas/check-phase-sphere.sh`
and `sh atlas/check-tests.sh` from the root. Independent tests enumerate
the windows and compute the relevant mod-two Betti number by matrix
rank for q = 2 through 5, including both critical radii.
