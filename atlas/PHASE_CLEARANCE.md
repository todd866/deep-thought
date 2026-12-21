# When coupling cannot increase phase memory capacity

On a d-dimensional torus of angular phases, measure distance by the
largest wrapped coordinate difference. A single feedback map F is a
bijection. Both F and its inverse are L-Lipschitz, L > 1. After applying
F an error can move the state anywhere within radius r > 0. A memory
region is a nonempty compact set A such that every point of A stays in
A after every allowed update. Distinct symbols use disjoint regions.

**For integer n ≥ 2, at r = π(L−1)/(n(L+1)) the maximum is n^d symbols.**
This upper bound allows coupled feedback and arbitrary region shapes,
including disconnected regions. The matching example uses the
[independent angular construction](ANGULAR_MEMORY.md).

For L = 3, n = 2, the error allowance is 45° on each phase simultaneously.
One phase holds a bit. Ten hold 1,024 symbols and 100 hold 2^100. The
number of bits grows linearly with dimension. This comparison fixes
per-coordinate error and distortion, without fixing total energy, total
noise power, or number of components.

## Why every region needs clearance

1. Let D(x) be the distance from x in A to its complement. For a proper
   region, D(Fx) ≥ r + D(x)/L. From any outside point move r towards Fx.
   Its new position must have a preimage outside A, or the error rule
   would put the original point in A. Apply the inverse Lipschitz bound.
   At a maximum of D this gives depth at least R = Lr/(L−1).
2. Take a closest pair across distinct regions, separated by g. Their
   images are at most Lg apart. Moving each image r toward the other
   keeps both in their respective regions. Thus g ≥ 2r/(L−1).
3. On a shortest path between deepest points, the two interior portions
   and the gap therefore require distance at least

       δ = 2R + 2r/(L−1) = 2r(L+1)/(L−1).

These steps hold in any metric space admitting distance-realising
segments. For a torus with the maximum metric, lift the difference to
shortest coordinate representatives and interpolate along that vector.

## Counting and attainment

At the stated tolerance δ = 2π/n. Partition each coordinate into n
half-open arcs of that length. Two deepest points in the same box would
be strictly closer than δ. There are n^d boxes. The boxes are used only
to count points. The protected regions need not respect their boundaries.

For attainment repeat the earlier sector map n times around each circle,
then take the coordinatewise product. The translated segments join at the
seams. Slopes on the lift lie in [1/L,L], as do the inverse slopes.
Applying these bounds to shortest lifts gives the circle bounds, and
taking maxima preserves them on the product. Cartesian products of the
closed protected intervals tolerate every allowed error independently.

[Lean](PhaseClearance.lean) proves the depth, gap, spacing, abstract
counting and wrapped torus upper bounds. The earlier Lean result checks
the optimal sector. Its periodic extension and product construction are
the paper argument above. Run `sh atlas/check-phase-clearance.sh` to
audit the ten new theorems.

Away from integral 2π/δ the box count gives only an upper bound of
ceil(2π/δ)^d. Independent sectors give floor(2π/δ)^d when the floor is
at least two. Whether coupled feedback can improve the latter requires
a separate argument. The theorem also leaves open stochastic errors,
history-dependent controllers and models allowing temporary exits.
