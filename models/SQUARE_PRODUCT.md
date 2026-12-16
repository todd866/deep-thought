# Equal performance with arbitrarily high-dimensional holes

In the [private message game](SQUARE_PARITY.md), choose $m$ two-round blocks followed by **one** final round. These protocols use exactly $2m$ shared random bits for $2m+1$ rounds. Each attains the minimum expected loss $(2/3)^{2m+1}/6$. All give the same uniform message distribution conditional on every row string.

Fix the earlier messages. Take the earlier row strings having nonzero final risk and count the positions where two strings differ. At radius $r$ fill a simplex on every set whose pairwise distances are at most $r$. This is the Vietoris–Rips complex for Hamming distance. Increasing $r$ changes the allowed size of an intervention. The dimension below belongs to this complex of alternative histories. It is not a claim about the dimension of a processor or spacetime.

For seven rounds, the [exact calculation](test_square_homology.py) gives these numbers for the all-zero message prefix.

| Three blocks | Vulnerable histories | Components at radius 1 | Components at radius 2 | Independent 3-cycles modulo boundaries at radius 2 |
|---|---:|---:|---:|---:|
| Disconnected | 64 | 8 | 1 | 8 |
| Path | 64 | 1 | 1 | 27 |

In general, $m$ disconnected blocks have $2^m$ components at radius one. All components merge at radius two. Yet for each $2\le k\le m$, at least $\binom{m}{k}2^k$ independent classes of dimension $2^{k-1}-1$ appear at radius $k-1$ and disappear at $k$. For path blocks replace $2^k$ by $3^k$. Homology here uses mod-two coefficients.

## How to combine blocks without paying for extra endings

Take the [square, path or disconnected examples](SQUARE_PATH.md). Run only their first two rounds with independent two-bit keys. Given the two rows and messages in a block, the compatible keys are equally probable. A vulnerable pair singles out one key. Otherwise the possible keys can be paired with different colors modulo three.

For the path and disconnected blocks use the colors in the original construction. For a square block transmit the row XOR its pad bit on rows zero and one, or a fresh fair bit on row two. Use the opposite of the decoded bit as Bob's target. The color is the sum of the pad bits modulo three. Pair ambiguous keys by toggling the first pad bit corresponding to row two. These finite properties are checked in the [block tests](test_square_product.py).

Bob adds all the colors modulo three. The last message bit adds zero or one to that sum to give his target. Alice can compute this rule from the keys and messages. If any block is ambiguous she takes the first such block, pairs keys there and leaves all other blocks fixed. The two complete keys have equal probability and distinct color sums. Assign opposite final bits to the two keys so both targets avoid her last row. Such an assignment always exists. For each key at most one bit is forbidden, and if both keys have forbidden bits those bits differ. Bob never needs to know which block supplied the pairing.

When every block is unambiguous, Alice sends an independent fair last bit. This preserves privacy and costs $1/9$ averaged over the last questions. Thus the vulnerable set is exactly the Cartesian product of the block sets, with $4^m$ points among $9^m$ inputs. Multiplying their fraction by $1/9$ gives the optimum. [Posterior replay](square_product.py) checks all nine ordered pairs of block types, every earlier input and message, and all three final rows.

## Connectivity and distance

A one-row change moves in one factor only. In a disconnected block choose either the three-vertex path or its isolated point. These independent choices label the $2^m$ components. A component choosing $j$ paths has $3^j$ vertices. Every point on the path differs from the isolated point in both entries. The minimum distance between two components is therefore twice the number of different choices. Allowing two-row changes joins the components by single block changes.

## Why the high-dimensional cycles survive the other vertices

Choose $k$ blocks and a single edge in each. Hold the others fixed. This embeds the binary $k$-cube isometrically because each edge changes one row. At radius $k-1$ only antipodal pairs are missing. The simplices choose at most one point from each of $2^{k-1}$ opposite pairs. This is the boundary of a cross-polytope, a sphere of dimension $D=2^{k-1}-1$. Concretely the sum of all facets is a nonzero mod-two cycle. Every ridge occurs twice and there are no higher simplices in this subcomplex.

The sphere could in principle bound a chain through **other** histories. To rule this out, cut each chosen edge in its block graph. The path and disconnected graphs are forests, so label the two sides by zero and one, giving any unrelated component a constant label. Read these $k$ labels on the full product. This map cannot increase Hamming distance and restricts to an inverse on the selected cube. It therefore retracts the full complex onto the sphere at this radius.

On a different choice of blocks or edges at least one output label is constant. The image lies in a face of the cube of diameter at most $k-1$, hence a simplex at this radius. Each retraction detects its own cycle and annihilates the others in homology. This proves independence. For square factors one can instead project onto any $k$ of the $2m$ binary coordinates, giving $\binom{2m}{k}$ independent classes.

At any earlier radius the projected complex misses a top facet containing two vertices at distance $k-1$. A top cycle in the sphere must use every facet or none, since swapping one antipodal choice crosses a shared ridge and connects the facet graph. Thus earlier classes cannot supply any nonzero combination of the detected cycles. At radius $k$ each selected cube becomes a simplex and fills its cycle.

## Scope of the calculation

[Mod-two elimination](square_homology.py) builds the ambient boundary matrices in the two degrees needed, then checks whether the selected cycles increase the rank of the boundary space. The lower bound need not be exact. Two square blocks have third Betti number nine at radius two, while the coordinate retractions certify only four classes. The general construction and retraction arguments above are written proofs.

[The full radius-two count](SQUARE_COUNT.md) gives the Betti numbers for every mixture of these blocks. Eight face cycles and one even-parity cycle account for all nine classes of the four-cube.
