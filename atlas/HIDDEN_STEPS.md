# Identical distance checks can hide a full turn

Walk around the 145 labels by repeatedly adding eight modulo 145.
Compare the resulting sequence of six-phase centres with a relabelled
sequence. Measure each consecutive distance and any 19 distances
spanning seven steps. Every measurement can agree exactly while
the first phase completes seven turns instead of eight.

## Construction

Each step-56 comparison covers seven consecutive increments along the
145-step cycle. Any 19 step-56 comparisons therefore cover at most 133
increments, leaving at least 12 of 145 uncovered.

Starting from constant increment `+8`, on nine uncovered edges change eight
`+8` to `-8` and one `+8` to `-9`. Every edge stays in `{±8, ±9}`,
preserving width 53, while subtracting 145 overall so the cycle sum remains
zero modulo 145. Integrating the increments around the cycle gives a map of
labels that need not be bijective.

The stronger obstruction holds whenever at least nine increments
are uncovered, regardless of how many chords were tested.
Consequently any successful test of this form must cover at least
137 increments and use at least 20 chords. [Seven](SEVEN.md) proves
that 23 suitably placed chords suffice. The minimum lies between
165 and 168 total comparisons within this design for arbitrary maps.

## Winding convention

Lean counts the unique signed integer steps in the interval from −72
to 72 that agree with the label changes modulo 145. The original sum
is 1160 and the modified sum is 1015. Dividing by 145 gives 8 and 7.
The first coordinate of [the code](PackedPhase.lean) has generator 1,
so joining successive first-phase samples by shortest arcs gives this
same winding. This interpolation is a modelling choice. Sampled
positions alone do not determine the intervening physical trajectory.

[Lean proof](HiddenSteps.lean) · [Verification script](check-hidden-steps.sh)
