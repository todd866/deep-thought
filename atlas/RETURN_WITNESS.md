# A finite witness for count errors and a rule for amplifying them

Let P(k,c) mean that a block of length k with count c is admissible.
For the geometric examples take blocks realised on a nonempty open
patch of starting phases with no boundary hit in that block. Include
the empty block. Counts add on concatenation.

## The repeatability premise

For each admissible block, find n ≥ k and two length-n segments with
counts u and u+1. Require that each segment starts with a copy of the
block and is followed by a copy. Matching block counts suffices.
For v in {u,u+1} we can now append or drop a copy, obtaining

    P(n+k,v+c)    and    P(n−k,v−c).

[Lean](PhaseEcho.lean) uses exactly these four conclusions as
`pairedReturns`. The two segments have errors differing by one at
every candidate rate λ. Some choice d = v−nλ therefore has |d| ≥ 1/2.
For a = c−kλ the new errors d+a and d−a satisfy

    max(|d+a|,|d−a|) = |d|+|a| ≥ |a|+1/2.

The choice can depend on λ. The new block needs its own pair at the
next step. Reusing a single pair indefinitely would be unjustified.

Lean verifies `growBlock`, `blockDepth` and `prefixUnbounded`. Starting
from the empty block, depth D forces some block error of at least D/2.
If every admissible block occurs in a sequence of prefix counts C,
that error is a difference of prefix errors, so some absolute prefix
error is at least D/4. Repeating for arbitrary depth excludes every
bounded-error constant rate.

## How the dynamics supply new pairs

Use the [isolated boundary point](ECHO_DISCREPANCY.md#a-boundary-point-without-a-partner-forces-drift)
p for a spherical section in transverse dimension at least two or for
the [shifted sinusoidal band](ECHO_BAND.md). For any admissible block
choose its open starting patch U. Pick j < −k and l > 0 with both T^j p
and T^l p in U by forward and backward density. Set n = l−j.
Perturb p to the two sides of its boundary, keeping those endpoints
inside U. On the finite itinerary from j through l+k−1, all other
boundary hits are excluded at p, so sufficiently small perturbations
give counts differing by exactly one in the middle segment. Each
resulting word persists on a nonempty open patch. Thus adding or
dropping a copy gives another admissible block. Every dense forward
orbit visits each patch, including orbits that hit a boundary elsewhere.

This supplies the Lean premises analytically. For the sphere the
bounded endpoint correction when passing from section counts to pulse
counts preserves unboundedness. No rate of growth in observation length
follows from depth alone.

## What can be certified from a finite record

[The checker](return_witness.py) uses integer prefix counts to verify
a supplied pair of positions. Its greedy search looks at a limited
number of later matching positions and may miss witnesses. A finite
chain never certifies unlimited repeatability.

For the first 20,000 bits of the numerical shifted-band example
(δ = 1/8), the search with reference 430677/1000000 reached block
lengths 1, 34, 480 and 4784. At that final length an independent scan
found counts 2053 and 2067 starting at zero-based offsets 5679 and
11047. Thus **every** fitted rate incurs at least seven ticks of error
on some block and at least 3.5 on some prefix. This certificate uses
only the two counts and their common length. Matched thresholds have
absolute error below 1.1 on every block by restarting the bound at
the block's initial phase. Their observed count spread here was one.

The numbers certify the generated bits. Floating-point generation is
not an exact orbit proof. [Tests](test_return_witness.py) check all
seven-bit words for small witnesses, malformed inputs and the two
20,000-bit records.

[Dyadic records](DYADIC_RECORD.md) reduce the premise to one recurrent
site with two completions and give an explicit unbounded binary example.
