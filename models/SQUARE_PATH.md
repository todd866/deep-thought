# Three topologies at one optimum

Play the [private binary game](SQUARE_PARITY.md) for three rounds with four shared states. Fix the first two message bits. A vertex is an earlier row pair with positive final loss probability. Join two vertices when changing just one earlier row takes one pair to the other. This is the induced Hamming graph on the vulnerable pairs, regarded as a one-dimensional complex. The choice of adjacency specifies what counts as a small intervention.

**Exactly three graph types occur at the optimum.** For message prefix 00 the following witnesses all have expected loss count $4/81$, four vulnerable pairs, conditional risk $1/9$ on each and a uniform message word for every row string.

| Graph | Vulnerable pairs | Components | Independent cycles |
|---|---|---:|---:|
| Square | 00, 01, 10, 11 | 1 | 1 |
| Path | 10, 00, 01, 21 | 1 | 0 |
| Path and isolated vertex | 10, 00, 01 and 22 | 2 | 0 |

For example, at prefix 00, each dot below marks a safe pair and each X a vulnerable one. The vertical axis is the first row question and the horizontal axis the second. Any two Xs on the same line are adjacent even if a dot lies between them.

```text
Square       Path         Disconnected
X X .        X X .        X X .
X X .        X . .        X . .
. . .        . X .        . . X
```

The independent cycle count is edges minus vertices plus components. These invariants concern the risk set under the specified moves. They do not determine the topology of any physical carrier.

## Why the list is complete

Fix a prefix $ab$. The [seed identification theorem](SQUARE_FIBERS.md) supplies exactly one forcing pair for each seed and distinct pairs for different seeds. With the seed fixed, a row can force either desired first bit by excluding the other. Likewise after bit $a$, there is a second row forcing $b$ **regardless of the earlier row**. Indeed Bob's distribution of legal second answers for the other bit, given the seed and first message, is independent of Alice's earlier row. If all three second rows could use that other bit, possibly following different earlier rows, choosing one compatible legal answer on each would contradict the parity obstruction. Perfect earlier play is essential here.

Thus each seed has exactly one first row forcing $a$. Two such rows could be extended by the same forced second row, violating uniqueness. The opposite first bit also has a unique forcing row, so the remaining row gives positive probability to both bits.

Group the four vertices by their first row. No group contains more than two. Indeed the four seeds are uniform and bit $a$ has probability one half at any first row. Each seed forcing $a$ contributes one quarter.

* **Sizes 2, 2, 0.** Each occupied group has two distinct second labels. Their label sets intersect in either one or two places. The two within-group edges are therefore joined by one or two cross edges, giving a path or a square.
* **Sizes 2, 1, 1.** Call the double row D and the other rows U and V. The seed forcing $a$ at U must force the opposite bit at D since D's two seeds already supply all the mass of $a$. Thus this seed can send $a$ at V with positive probability. If the singleton vertices had the same second label, then on the V pair the U seed could emit $ab$ with positive probability by the history-independent forcing property. The V seed already accounts for the full probability $1/4$ there. Hence the singleton labels are distinct. One or both attach to the double row, giving the disconnected graph or a path.

## Constructing the two less regular examples

The [parity pad](square_parity.py) supplies the square. The [other two protocols](square_path.py) start with independent fair bits $u,v$. Number rows and columns from zero. Alice always answers 110 on row zero and 000 elsewhere. Bob places his single 1 in row zero for columns zero and one. In column two he places it at a target row computed from the seed and messages so far. A loss occurs only when that column meets the target row.

1. On first row zero send $a=u$, on row $1+v$ send $1-u$, and on the remaining row send a fair bit. Set $l=a\oplus u$. Bob targets $1+v$ if $l=0$ and zero otherwise.
2. Use the ordered pair $(0,1)$ except in the disconnected protocol with $l=1$, where it is $(0,2)$. On a row of index $j$ in that pair send $b=j\oplus v$. Bob targets the other member, at index $1-(b\oplus v)$. On the unlisted row send a fair bit unless the first message was also randomized. In that case send $l$ for the path and $v\oplus l\oplus1$ for the disconnected graph.
3. Set a color to $v$ for $l=0$. For $l=1$, the path uses 2 if $b=0$ and $1-v$ otherwise. The disconnected protocol uses the entry indexed by $v$ in $(2,0)$ if $b=0$ or $(1,2)$ if $b=1$. Bob targets the color plus the final bit modulo three. Alice computes the possible seeds from her earlier rows and the two messages. With a unique seed she sends a fair bit. With two possible seeds she assigns complementary bits so both targets avoid her current row, trying the lexicographically first assignment first.

[Exact checks](test_square_path.py) verify that the assignment always exists, compare every legal question string with the uniform message law, check causality and replay the line parities and crossings. The checks also enumerate the 126 four-vertex subsets of the nine earlier inputs. The necessary constraints retain nine squares, 36 paths and 36 disconnected sets. These are labelled subsets, not counts of protocols.

[Products of these games](SQUARE_PRODUCT.md) give optimal strategies with exponentially many components and cycles of unbounded dimension under the Hamming distance filtration.

[Lean census](SquarePath.lean) checks the three degree histograms and their counts on all 126 subsets without axioms. It takes the two row constraints as the filter. Their derivation from game optimality is the written argument above.
