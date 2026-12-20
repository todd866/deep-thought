# A quantitative cost for compressing phase geometry

For n independent circular phases, let D be the ratio between the
largest and smallest scale factors applied to Euclidean chord lengths.
A common rescaling does not affect D. If any two distinct inputs
coincide in the record, there is no positive lower scale.

Every encoding into d real coordinates with finite distortion satisfies

    2n ≤ d [1 + (2n−1)(D²−1)²].

For d = n+1 the resulting lower bounds, rounded down, are

| Phases | Coordinates | Minimum spread D |
|---:|---:|---:|
| 2 | 3 | 1.1547 |
| 8 | 9 | 1.1080 |
| 64 | 65 | 1.0427 |
| 1,024 | 1,025 | 1.01098 |

Thus 1,024 phases cannot fit into 1,025 coordinates with only a 1.09%
spread in scale. This is a worst-pair guarantee, with no assumption
of linearity or continuity. A decreasing lower bound does not show
that distortion actually decreases with dimension.

## Proof and scope

Use the reference point and the 2n quarter-turns from the
[exact dimension proof](TIGHT_TORUS.md). If squared scales lie between
c and c(1+e), the encoded displacements have squared lengths at least
2c and pairwise dot products of magnitude at most 2ce by polarisation.
Normalising gives 2n unit vectors with absolute pairwise inner products
at most e. The Welch bound yields the result with e = D²−1.

[Lean](ChordLoss.lean) derives the frame inequality by rearranging
finite sums and applying Cauchy–Schwarz. It verifies the general result
and the rational 1.09% exclusion directly.

For these finite samples alone, when d = 2n−1 equality is possible.
Send the reference to zero and the tips to the centred standard basis
in the zero-sum hyperplane. Then D² = 2n/(2n−1). Exact arithmetic
checks this construction. Extending it to the entire torus with the
same distortion is a separate question.

Run `sh atlas/check-chord-loss.sh` and
`sh atlas/check-tests.sh -p test_chord_loss.py`.
