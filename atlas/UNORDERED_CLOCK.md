# Can a collection of records supply its own order?

Input is a finite nonempty bag of distinct binary snapshots on the same
named coordinates. There are no timestamps, given neighbours, transition
law or designated blank. Ask if the collection admits an ordering in
which each coordinate changes at most once, in either direction.

**The order, if it exists, is unique up to reversal.** Its natural length
counts changed coordinates. Nothing here fixes elapsed seconds, resolves
simultaneous writes or distinguishes two identical snapshots.

## A static criterion

For Hamming distance D find a farthest pair a,b. Sort all snapshots by
D(a,x). Reject ties. Accept exactly when the sum of consecutive distances
equals D(a,b). Equivalently, some anchor a must satisfy for every pair i,j

    D(a,i) + D(i,j) = D(a,j)   or   D(a,j) + D(i,j) = D(a,i).

In either test, the resulting coordinates t(x) = D(a,x) give
D(i,j) = |t(i)−t(j)|. For the path test each coordinate contributes
its number of changes to path length and that number modulo two to
endpoint distance. Equality holds exactly when each changes at most once.
For the anchor test the displayed alternatives directly give the distance
formula, which telescopes on sorting. Conversely, any admissible order
adds distances along subpaths. Its two endpoints uniquely realise the
diameter for two or more records, and sorting from one recovers that order.

Triple tests alone fail. Each three of 00, 01, 10, 11 fit an order.
All four require at least three changes along a path in two coordinates.
For distinct noiseless records the global test is a recognition algorithm.
It does not assume that a chronology exists.

## Sharp noise thresholds

Suppose an admissible clean history exists. Each observed snapshot has
at most e bit errors, adversarial and possibly correlated. Write g for
the minimum number of changed bits between successive clean snapshots.

* With unknown bit polarities, g > 4e suffices for recovery up to reversal.
  Each measured distance differs from the clean one by at most 2e.
  Every non-diameter pair falls short by at least g, so the observed
  diameter still locates the endpoints. From one endpoint any two clean
  distances differ by at least g, and sorting recovers the order. The
  implementation finds an endpoint in one scan from any record. Every
  interior point lies at least g closer than the farther endpoint on
  its side, so a farthest point must be an endpoint.
* Given a correct blank vector encoding each coordinate's unwritten
  value, g > 2e suffices for directed recovery. Distances to that fixed
  blank increase by the number of writes and each incurs error at most e.
  The blank may precede all available snapshots.

The noisy decoder uses a promise. Passing its sorting step does not
certify that a clean history exists. For e > 0 both strict bounds are
necessary in the worst case, even with just three labelled snapshots.

For the first boundary take disjoint coordinate groups U,V,W of size
2e and Y of size 4e. Juxtaposition denotes union of set bits.

| Label | Clean history one | Clean history two |
|---|---|---|
| A | empty | V |
| B | UV | UVW |
| C | UVY | VY |

The first order is ABC and the second BAC. Both have gaps 4e and no
coordinate changes twice. Each row differs in exactly 2e places, so
one common midpoint per row lies within e errors of either history.
For the directed boundary take clean records empty, U, UV with blank
empty. Observe two disjoint halves of U and then UV. Interchanging the
first two clean labels is equally compatible at gap 2e.

## Interpretation and checks

The static geometry can supply betweenness. A polarity convention adds
direction. The [playback test](ARROW_COMMIT.md) addresses a different
problem in which ordering is given and the observer must decide which
way it runs. This construction explains neither the physical origin of
write-once records nor why a universe should admit one global order.
A square can also describe two independently available writes.

[Lean](UnorderedClock.lean) checks the anchor implication, Hamming
additivity and perturbation, polarity error, endpoint and sorting
inequalities, middle recovery and reversal. The sharp examples and
assembly are on paper. [Audit](check-unordered-clock.sh).
[Tests](test_unordered_clock.py) compare [recognition](unordered_clock.py)
with every candidate order for sets of up to five three-bit words,
enumerate single errors for minimal spaced triples, and exercise both
boundary collisions.

[Concurrent events](CONCURRENT_CLOCK.md) interprets a complete catalogue of possible configurations and tests schedule independence.
