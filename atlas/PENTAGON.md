# A forced five-cycle in every sufficiently wide interval

In the [two-reader relay](RELAY.md) with at most eight public labels,
fix the first sender's offset. Its row is the set of possible broadcasts
as the other offset varies. Draw an edge between private symbols when
their rows are disjoint.

**Every open interval of width greater than 8/5 contains five offsets
whose private symbols form an induced five-cycle.** This holds for any
finite first alphabet and needs no regularity of the encoder. With five
symbols total the entire graph is forced, and each symbol occurs in every
such interval. Swapping readers gives the same result for the other link.

## Why the cycle appears

* For offsets separated by strictly between 4/5 and 6/5, opposite bits
  can produce the same observation. Their public rows must be disjoint.
* Each row needs at least three labels to serve the other reader.
  Three mutually disjoint rows would use nine. So there are no triangles.
* Pick two offsets x and x + 5t carrying the same symbol inside a tiny
  central interval. A finite alphabet guarantees such a pair. Walk
  alternately by 4/5 + t and −6/5 + t, starting and ending with the
  positive step. These five steps return to the original symbol.
  The intermediate offsets stay inside the given window when the pair
  lies more than 4/5 from both ends and 0 < t < 2/5.
* A closed five-step walk without loops or triangles has five distinct
  vertices and no chords. The missing chords mean those pairs of rows
  share at least one public label.

The threshold is sharp. In the five-bin construction the open interval
(2/5, 2) misses symbol zero. A separate three-step argument excludes
equal symbols at all separations strictly between 2/5 and 8/5.

This determines a graph of distinguishability. It gives no requirement
for a physical five-node circuit or periodic motion in time.

[Lean proofs](Pentagon.lean) include the exact endpoint counterexample.
Run `sh atlas/check-pentagon.sh` and `sh atlas/check-tests.sh -p '*slip*.py'`.
