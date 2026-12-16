# More observations can remove a loop even when the count rises

Hold the intervention radius fixed at **one row** in the [product game](SQUARE_PRODUCT.md). At observation tick $t$ fix the messages seen through that tick. Keep exactly the earlier row strings admitting a positive-risk completion. Join strings differing in one entry and fill all cliques. We stop before the final question. Forgetting later rows maps a longer record to a shorter one. A loop in the shorter record **lifts** if it is the image of a cycle in the longer record, in homology over the two-element field.

Take a square block followed by either a path or a disconnected block and then the final decision. The two protocols have identical behavior through tick three. In particular they give the same forecast of the eventual loss even conditional on the hidden key and all earlier questions, replies and messages. Yet their fourth-tick projections differ.

| Last block | Loops at tick 3 | Earlier classes that lift | Loops at tick 4 | Kernel dimension |
|---|---:|---:|---:|---:|
| Path | 9 | 9 | 13 | 4 |
| Disconnected | 9 | 6 | 10 | 4 |

In the second protocol three independent earlier directions have no lift, even as the loop count increases. No further extension can restore them because every longer projection factors through tick four.

## Why even the forecasts agree

Both protocols use the same [first move of the second block](square_path.py). The first block either leaves several compatible keys or identifies one. If it leaves several, the [pairing rule](SQUARE_PRODUCT.md) guarantees a win. If tick three randomized its message, its actual second-block key cannot be singled out by the full prefix. Its likelihood was already at most one half and cannot rise on extension, while identification requires likelihood one by the uniform seed and message laws.

In the remaining case the tick-three message was forced for the given row and actual seed. The fourth row forces another bit on two of its three values, yielding a unique compatible key. On the third value it randomizes. The unique case has final risk $1/9$ over the last questions and fresh coin, giving conditional risk $2/27$ before the fourth row arrives. Both protocols give the same two forecasts, zero and $2/27$, on the same histories. The distinguishing information is which fourth row supplies the extra randomization. The argument assumes uniform independent future questions. It does not give equality under arbitrary interventions.

## Complete blocks and partial blocks

At a complete boundary the vulnerable set is a Cartesian product. A projection forgetting any suffix of blocks has a section obtained by appending a fixed vulnerable continuation. Both maps are nonexpanding. Thus at **every fixed radius and in any degree**, all earlier homology classes at complete boundaries lift through arbitrarily many further blocks. The same section argument works when the added suffix ends halfway through a block.

In a partial block the available first rows are 0 and 1 for a square, and all three rows for either other block. These sets are independent of the unseen message bit. They follow by projecting each of the [three possible shapes](SQUARE_PATH.md) for each message prefix onto the first coordinate. At radius one the partial factor is a filled simplex on $a=2$ or $3$ vertices.

Suppose the earlier completed graph has $V$ vertices, $C$ components and first Betti number $h$. The partial complex consists of $a$ copies of that graph joined by a simplex at each earlier vertex. Mixed triangles cannot occur since changing both coordinates costs two. Replace each simplex by a spanning tree relative to its vertices. The loop count is

$$a h+(a-1)(V-C).$$

Completing a square or path gives a connected last factor covering all earlier labels. Every loop in the partial complex lifts. For horizontal edges choose a representative at each label. For a vertical move connect the representatives by a path in the last factor. Its projection is homologous relative to endpoints to the requested move inside the simplex.

For a disconnected last factor, the three-vertex path covers labels 0 and 1 and the isolated vertex covers label 2. The projected image is the sum of the loops on the first two layers and the loops on the separate third layer. Both lift by the same path argument. No later edge joins these two pieces. Their inclusion is injective on first homology because each vertical simplex can be reduced to a tree retaining the 0-to-1 edge. The rank is therefore $3h+(V-C)$ and the deficit exactly $V-C$.

For comparison the completed graph has $4h+eV-4C+C'$ loops, where $e$ is the new block's edge count and $C'$ is the new component count. This follows by counting vertices and edges in the graph product. In the example $V=4$, $C=h=1$.

## Two different parameters

Increasing the [allowed number of row edits](SQUARE_SCALE.md) gives forward inclusions with short positive-degree persistence. Increasing the **number of observed rounds** gives backward projections that split at completed boundaries. A round is an event in this protocol. No clock duration or thermodynamic cost is assumed.

[Exact tests](test_square_time.py) compare [projected cycle bases](square_time.py) with the formulas for all block strings through three blocks using both last message bits. They check every two-block message completion, both forecasts conditional on the actual keys and the lack of late recovery in a six-tick example. The general formulas are written arguments.
