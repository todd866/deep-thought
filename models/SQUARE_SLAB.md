# How long must a shared sign take to form?

In the [periodic code](SQUARE_MEMBRANE.md) every horizontal layer has the same product of facet signs, a fair bit T written as ±1. Suppose the system starts from independent classical sources, with all common randomness counted as a source. Each source can contain a whole trajectory, including infinitely many oscillator modes. Suppose there are L layers and each independent source can affect at most k of their products. Use fixed sets of possible influences, including control flow, before the source values are drawn.

**Exact generation requires some source to reach every layer.** If the dynamics moves information at most one layer per tick on a ring, local independent initial conditions require at least floor(L/2) ticks. Reversible dynamics obey the same bound. This concerns the full hidden sign array or its exact products. Noisy public records can be closer together.

### A quantitative gap

The total variation distance of any generated law from the target sign array law is at least

$$1/2 - (1-2^{-k/L})^{L/k}.$$

For L = 8, one-layer propagation per tick gives these lower bounds, rounded down.

| Ticks | Maximum layers reached | Distance at least |
|---:|---:|---:|
| 0 | 1 | 0.49999999 |
| 1 | 3 | 0.48039524 |
| 2 | 5 | 0.31222442 |
| 3 | 7 | 0.09367001 |
| 4 | 8 | 0 |

To see this, let pᵢ be the probability layer i is positive and a their arithmetic mean. The probability of all positive products is at most (∏ pᵢ)^(1/k) ≤ a^(L/k). Indeed integrate the product of the layer indicators one source at a time. At most k factors depend on that source. Apply Hölder with exponent k to each of them, padding with constants. Each factor becomes its conditional kth norm. Iteration over independent inputs leaves the product of the individual kth norms. For countably many independent inputs, approximate the indicators by their conditional expectations on finite prefixes and use bounded convergence in L¹. Similarly the probability of all negatives is at most (1−a)^(L/k).

The target assigns half its mass to each of these disjoint events. Write m = L/k. Overlap on the layer products is bounded by min(1/2,a^m) + min(1/2,(1−a)^m). By symmetry take a ≥ 1/2. Until a = 2^(−1/m) this expression is convex, and afterwards it decreases. Evaluating at the endpoints gives the bound. Taking layer products can only decrease total variation.

If k divides L the bound is attained under the reach constraint. Partition the layers into m consecutive slabs of k layers. Each slab uses an independent sign with positive probability 2^(−1/m). Use that sign on the twisted column throughout its slab and draw the usual independent ridge masks. A mask affecting a horizontal product cancels there, and the slab sign reaches only k products. Conditional on unanimous slab signs, the entire array has the corresponding target sector law. Mixed signs have disjoint support from both sectors. Attainability here only assumes the specified reach, with no extra gate depth claim.

### What if inconsistent runs are discarded?

If the accepted outputs have the exact target law, the acceptance probability s obeys s/2 ≤ min(a^m,(1−a)^m), so **s ≤ 2^(1−L/k)**. Equal fair slab signs with acceptance only on unanimity attain it when k divides L. The selector may inspect the entire run. Its communication cost is separate.

### A reversible construction and an obstruction

A fair sign can come from the half-circle containing one uniform rotor phase. Use a blank classical bit at every other height on the twisted column. At each tick XOR the sign bit into the next blanks on both fronts, assigning one parent to the antipodal site. This is a layer of reversible updates with shared controls permitted. After floor(L/2) ticks every height has the sign. Computing each facet from adjacent independent ridge phases and the propagated bit using blank outputs produces the desired law. Retain the inputs and reverse the broadcast after copying out the facets. The tick count measures vertical communication to supply the common sign, allowing local processing of the incident masks. It assumes initialized blanks and prescribed coupling.

For comparison, put a single ordinary periodic phase field on vertices. Use antisymmetric nearest-turn phase increments on edges with a fixed orientation for ties. The sum around each face is an integer winding. Writing a wrapped increment as the raw phase difference minus an integer shows that the winding modulo two is the boundary sum of those edge integers. Multiplying winding signs over **any closed face chain** therefore gives +1. This rule can make local defects and satisfy every cube constraint but it never samples the negative sector on the 3D torus. More evolution of the same periodic field cannot change that identity. A different encoding is necessary.

[Directed rounding](square_slab.py) encloses the eight-layer bounds. The [tests](test_square_slab.py) check all 4,096 local rule triples on three overlapping inputs, enumerate mask cosets on a small grid, and reverse the broadcast for ring lengths 3 through 17. The argument allows arbitrary classical update functions. It does not assume that a physical oscillator ensemble implements the encoding.

[Coupling two phase fields by crossings](SQUARE_CUP.md) generates both sectors and separates an asymptotically fair distribution from a stable record.
