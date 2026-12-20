# A collective distinction can outlast its microscopic evidence

Imagine two histories of a population. Enough relationships have changed
that nobody can say exactly who related to whom in which way. Can the group
still tell which collective pattern it had? In the [binary link model](FIVE_REPAIR.md)
there is a large range where the answer is guaranteed to be yes.

| Surviving members | Links | Wrong links tolerated for the collective bit | For the bit and every original link |
|---:|---:|---:|---:|
| 5 | 10 | 1 | 1 |
| 8 | 28 | 5 | 3 |
| 16 | 120 | 27 | 7 |
| 64 | 2,016 | 495 | 31 |
| 100 | 4,950 | 1,224 | 49 |

These are exact worst-case limits for a complete network. The collective
bit remains recoverable with nearly a quarter of all relationships wrong as
the network grows. The tolerable fraction for exact reconstruction tends to
zero. The bit is highly redundant by construction. This is a structural
possibility for collective persistence, not evidence for how life began.

## Geometry of the two limits

Fix the surviving network. Record each undirected edge once. Its original
value is c XOR xᵢ XOR xⱼ for a common bit c and one latent bit per member.
Only the edges are observed. An unknown set of at most t edges can be wrong.
The reader may inspect the entire damaged network. No assumption of
independent errors is needed.

Compare two possible histories by colouring each member according to
whether its latent bit changed.

* If c changed, the histories differ exactly on edges joining **equal**
  colours. Let D be the smallest such count over all colourings. It is
  the number of links one must delete to make the graph bipartite.
* If c stayed fixed, the histories differ exactly on edges joining
  **different** colours. Let L be the smallest positive such count.
  A bridge makes L equal to one.

A single observation can fit both histories precisely when at most 2t
edges differ. Split those disagreements between the two histories to
construct a shared observation. Thus the bit is recoverable exactly when
2t < D. Recovering the original links as well requires 2t < L whenever
a positive cut exists. The latent assignment itself can be complemented
without changing any link.

For a complete graph D = n(n−1)/2 − floor(n²/4) by the most even split,
and L = n−1 by isolating a single member. On a bipartite graph even a
perfect observation cannot identify c. Three triangles joined in a chain
by bridges give a different extreme. Each triangle forces a same-colour
edge, so the bit survives one error, while a single bridge error can
make the original network ambiguous.

## What is established

[Lean](CollectiveGap.lean) proves the arbitrary-network criteria, existence
of readers, the complete-network bounds and the converse ambiguities.
The readers establish what can be inferred in principle. They do not supply
a distributed physical repair mechanism at these limits. The earlier
[three-route construction](FIVE_REPAIR.md) supplies one for a single error.

Run `sh atlas/check-collective-gap.sh` and
`sh atlas/check-tests.sh -p test_collective_gap.py`.
