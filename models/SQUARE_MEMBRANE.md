# A fixed measurement budget with two different memory times

On a periodic 8 × 8 × 8 grid, let every square face emit 64 [quarter-turn pairs](SQUARE_FRAME.md). One fair global sign T stays fixed. Compare two lifetimes for the hidden signs used to encode it.

| Schedule | Bound on identifying T |
|---|---:|
| Redraw the masks independently after every four rounds | Below 50.002% for any joint reader |
| Keep the masks for all 64 rounds | Above 99.788% for a likelihood decoder |

Each schedule uses 1,536 faces and 196,608 preparations. Starting angles are fresh, independent and uniform for **every pair** in both schedules. Each preparation has squared radius one. Only the sign memory changes. Readers have the A,C,D systems with the fixed measurement gap and no extra queries. These are probability bounds. No large-grid decoder was run and no computational efficiency is assumed.

## The sign rule in dimension d

Take a periodic cubical grid of side L ≥ 3 in dimension d ≥ 2. A facet is a (d−1)-cell, and a ridge is a (d−2)-cell. Independently assign a fair sign to each ridge. A facet sign h multiplies its boundary ridge signs. Additionally multiply by T on the horizontal facets based at horizontal coordinates all zero, one at each height. Each d-cell has positive boundary product. An entire horizontal layer has product T.

A block holds these masks for r rounds, then replaces them. Observing exact signs reveals T precisely when the observed facets support a mod-two cycle meeting the twisted column oddly. This follows by the [boundary matrix argument](SQUARE_FLUX.md). Every such cycle contains at least L^(d−1) facets. To see this, the number of horizontal facets modulo two in a column is the same as in any neighbouring column. Sum the zero-boundary equations on their common ridges over height. Vertical contributions occur twice. Thus every column must have odd count. A horizontal layer attains the minimum.

## Short memory forces an exponential cost in layer size

The full conditional pair law is A+hB. Let p = ∑ B²/A = 30721841/379758750. For expected squared posterior mean of T, [the reveal comparison](SQUARE_FLUX.md) lets us replace each pair by a perfect sign with independent probability p and a blank otherwise. The argument conditions on all other outputs, including repeats. A block therefore reveals each facet with probability q = 1−(1−p)^r. Different blocks have independent masks, so no information survives unless at least one block has an informative revealed cycle.

Slice in the first and last directions, fixing every intermediate coordinate inside a unit interval. There are L^(d−2) disjoint sets of facets that can contribute to these slices. In a slice, horizontal facets give horizontal edges and facets normal to the first direction give vertical edges. Every slice of an informative cycle is an even graph by the ridge equations and has odd horizontal winding by the column parity. Consequently every slice must contain a revealed winding loop. This necessary condition alone suffices for the bound.

By the [weighted walk argument](SQUARE_FLUX.md), each slice succeeds with probability at most Lq z^(1−L) whenever z > 1, qz < 1 and q(z+1/z+2) ≤ 1+3q². For r = 1,2,3,4 take z = 10.5,4,2.5,1.7 respectively. Independent reveals in disjoint slices and a union bound over N blocks give

$$P(\text{correct}) ≤ (1+\sqrt{N(Lq z^{1-L})^{L^{d-2}}})/2.$$

For fixed d each of these repeat counts therefore requires exponentially many blocks in L^(d−1) for 75% accuracy. With d = 3, L = 8 and r = 4 the necessary count is 2,645,842,535 blocks. The table uses only 16.

## Longer memory lets the readers correct errors

On the dual grid each facet is a bond. The negative bonds have even degree at every vertex by the d-cell equation. Choose an assignment maximizing the conditional likelihood of all observations among **all** even bond sets. This larger search allows every global sector. Read the sign product across a horizontal layer from the chosen assignment.

The difference from truth is even, hence a union of edge-disjoint simple cycles. A wrong answer implies one cycle with odd vertical winding. Removing that cycle from the difference preserves feasibility. Optimality therefore implies that on this cycle alone the flipped assignment has likelihood at least that of the truth.

For a specified cycle of length k, condition on the true signs. The expected square root of the flipped-to-true likelihood ratio is β^(rk), where β = ∑√(A²−B²) < 0.958 by rounding the 16 roots upwards. Markov's inequality bounds the chance of a favourable flip by this same number. Start the cycle at one of L^(d−1) upward seam bonds. There are at most (2d−1)^(k−1) continuations per start, and k ≥ L. With f = (2d−1)·0.958^r < 1, the error is at most

$$L^{d-1} f^L / [(2d−1)(1−f)].$$

For any fixed dimension, a sufficiently large **constant** r makes the one-block error vanish as L grows. Thus local sign persistence can change the scaling of global readout even when the phase is completely reset. The bounds leave the intermediate repeat counts open. They do not locate a critical lifetime or explain the origin of the sign constraints.

The [integer and rational bounds](square_membrane.py) reproduce the comparison. The [tests](test_square_membrane.py) check the erasure inequality on short repeats, all closed chains of a small periodic cube, the likelihood flip condition on small graphs and the numerical bounds.

[Forming the shared sign](SQUARE_SLAB.md) imposes a separate communication requirement even for reversible classical dynamics.
