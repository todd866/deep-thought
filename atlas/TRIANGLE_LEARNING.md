# Learning a code from joint readings

Can a collection of [harmonic pair readers](RESOLUTION.md#a-constructive-pair-reader) learn useful constraints without a list of valid words? This model learns a different code from the BCH example. It assumes a structured source and stable channel identities. It explains how an observer can acquire constraints already present in its environment. The origin of that structure remains open.

## An unlabelled experiment

Eight hidden binary phases produce 28 visible channels, one per unordered pair. At each sample draw fresh independent fair bits x_i and report

    y_ij = x_i XOR x_j XOR b_ij XOR noise_ij.

The offsets b are fixed and arbitrary. Each noise bit flips independently with probability 0.1. The learner receives 28 shuffled columns in a fixed order, without endpoints, latent phases, offsets or clean examples. Each channel and each pair of distinct channels are uniform. An endpoint appearing only once supplies a fair mask.

For each triple average (−1) raised to its observed parity. Only triangles have no odd-degree vertex. Their true mean is ±(1−2p)³ = ±0.512, with sign determined by the offset parity. All other means vanish. Keep absolute sample means above 0.256 and save their signs.

At 1,024 independent samples the probability of any incorrect check or sign is at most

    2 × 3276 × exp(−1024 × 0.256² / 2) < 2 × 10⁻¹¹.

For a single ±1 observation the centred log moment generating function and its slope vanish at zero. Its second derivative is the variance under exponential reweighting, at most one. Integrating twice, multiplying moment bounds across samples and applying Markov at parameter 0.256 gives the one-sided bound. Sum both tails over triples. No independence between triples is needed. A repeated constant input defeats identification by making all triples appear stable.

## Using the learned constraints

Each channel has six triangular predictions from two other readings plus its learned offset parity. Vote once for each prediction and once for the channel itself. For a fixed target the seven votes use disjoint channel sets. Any three corrupt channels can spoil at most three votes. This recovers the clean 28-bit observation, containing seven independent bits because globally flipping every vertex changes nothing. A correlated flip of all seven channels touching one vertex produces another valid word. No check can detect that substitution.

## The topological limit

For any simple graph, write each learned triangle as a binary edge mask. A loop parity follows from those checks exactly when its mask is an XOR of triangle masks. Forward substitution proves sufficiency. In the other direction, eliminate triangle rows over the binary field. If the target retains a free pivot, set that free coordinate to one, the other free coordinates to zero and solve the homogeneous rows for their pivots. The resulting offset change preserves all triangle checks and reverses the target. The [certificate routine](triangle_learning.py) returns either the subset or the invisible change.

Thus the unresolved loop parities are measured by first homology over the binary field of the complex filled by the learned triangles. On a complete graph every cycle fans into triangles. For a square with one private triangle attached to each edge, there are 12 edges, eight vertices and four independent triangle boundaries. The cycle space has dimension five, leaving exactly one unresolved bit. Flipping one square edge and one private companion reverses it. Adding a diagonal and both new triangle checks resolves it.

The ambiguity concerns the retained triple statistics. A four-channel reader can measure the missing square parity directly. This is an example where the right response to an ambiguous record is to change which observations are retained.

## Verification

[Lean](TriangleLearning.lean) checks triangle cancellation, prediction, the local flip counterexample, noise bias and threshold separation given accurate means. The probability estimate, voting argument and homology criterion are derived above. [Tests](test_triangle_learning.py) learn all 56 signed checks in one seeded run, exercise all 3,683 masks of weight at most three on one word, compare full populations around the hole and validate both certificate types over all 4,096 edge masks of the ring. The software uses a central triple scan. No biological learning mechanism or continuous phase locking is established.

## Contradiction or missing information?

Before relying on learned signs, run [audit(rows_from_checks(checks))](parity_audit.py). It returns a satisfying assignment or the indices of an inclusion-minimal contradiction. The unsigned loop certificate alone cannot detect conflicting signs.

On the boundary of a tetrahedron, every edge appears twice. The XOR of all four required face signs must vanish. Flip one sign and every three faces still admit assignments, yet all four together imply 0 = 1. The audit identifies the whole boundary. It cannot tell which face was mislearned. If all signs vanish, three independent edge choices remain free but every loop parity is fixed.

Elimination retains a basis of independent original masks. Each dependent row has a unique expression in that basis. If the predicted sign disagrees, combining that row with precisely its supporting basis rows gives a contradiction. No proper subset can contradict, by independence and uniqueness. A shorter contradiction may involve other dependent rows. The [tests](test_parity_audit.py) compare witnesses with brute force on small systems and include a learned tetrahedron with a deliberately reversed sign.

## Lean replay

[Export](parity_export.py) renders both the input rows and the contradictory witness as data. [Lean](ParityProof.lean) checks membership of each selected row and that the selected XOR is zero on masks and one on signs. If an assignment satisfied all input rows, linearity would make its value at zero equal one. The proof covers ordinary bit assignments by summing selected test bits. It needs no trust in the search algorithm for that implication.

Run `sh atlas/check_parity.sh` from the project root. It checks the tetrahedron, a magic square with even rows and odd columns, and a 1,000-bit example. Negative controls change an input sign behind the witness and drop a necessary witness row.

The conclusion concerns exactly the rendered equations. Check those against the intended model independently. The proof certifies inconsistency, leaving witness minimality and the accuracy of learned signs outside the claim. For the magic square it rules out a single preassigned classical table. It makes no assertion about a quantum strategy.

## Three outcomes for one loop

[Query exporter](parity_query.py) and [Lean semantics](ParityQuery.lean) ask whether the four square edges have odd parity (mask 15). Run `sh atlas/check_parity.sh` to reproduce all three certificates.

| Record | Lean result | Evidence |
|---|---|---|
| Four outer triangle checks, each even | Open | Words 0 and 2056 satisfy every check and give opposite answers. |
| Add two faces sharing a diagonal, one odd and one even | Forced odd | Word 6152 satisfies all checks. XOR of the new faces cancels the diagonal and leaves the square. |
| Also assert an even square | Inconsistent | The two new faces and the square combine to zero mask with odd sign. |

Forcing requires existence as well as agreement across all models. This prevents an empty model class from supporting both answers vacuously. The gate also rejects passing the same word twice for openness and reversing the forced answer. These are per-instance proofs about signed binary records. The search procedure itself is tested against brute force and remains outside the trusted proof.
