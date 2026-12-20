# Branching avoids exponential precision loss

The [serial encoding](TORUS_ENCODING.md) maps k independent circular phases
into k + 1 real coordinates. One pair of opposite innermost phases ends
up only 4/3ᵏ apart. That loss is avoidable at the same coordinate count.

For k phases let d be the smallest integer with k < 2ᵈ. Measure input
distance D by the Euclidean distance between the lists of unit complex
numbers, using straight chords. Measure output distance E in the k + 1
real coordinates. The balanced construction satisfies

    D / 2ᵈ ≤ E ≤ D

for every pair. Since 2ᵈ ≤ 2k + 1, decoding amplifies distances between
valid records by at most a linear factor. This says nothing about what
an observer can recover from the separate constant public readings.

| Phases | Real coordinates | Maximum inverse factor from the bound |
|---:|---:|---:|
| 20 | 21 | 32 |
| 500 | 501 | 512 |
| 1,000 | 1,001 | 1,024 |

## Construction and estimate

Start with incoming scalar zero. At a node carrying phase z and incoming
scalar a, send the real and imaginary parts of (1+a)z/2 to two children.
Split the remaining phases as evenly as possible between them. Empty
branches emit their incoming scalar. Each split increases the number of
output coordinates by one.

For two incoming values a,b and unit phases z,w, four times the squared
distance between the two outgoing pairs is exactly

    (a−b)² + (1+a)(1+b)|z−w|².

At depth j, the incoming values have magnitude at most 1−2⁻ʲ. This keeps
every radius positive. The identity lets the proof track incoming
differences and new phase differences separately as it combines the
branches. A coarse per-layer bound on both together would lose precision.

The bound is attained in this construction. Use +i versus −i at the root
and +i everywhere below. Only the rightmost leaf changes. The difference
halves at every split along that deepest branch, giving E = 2/2ᵈ for
D = 2. This witness is a paper argument with exact rational tests. We
make no claim of optimality across other encoders.

[Lean proof](BalancedTorus.lean) · [Exact checks](test_balanced_torus.py).
Run `sh atlas/check-balanced-torus.sh` and
`sh atlas/check-tests.sh -p test_balanced_torus.py`.
