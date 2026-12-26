# One continuous history, sparse observations

A clock that counts unobserved steps can substitute for independent starts
in one respect. Against the [same unknown loop](ARROW_BLIND.md) with period
at most P, a deterministic observer can read O(√(P log P)) bits **on one
trajectory** and catch every loop, with false alarm below 0.7%. It needs
P+156 elapsed bit positions. This matches the observation order achieved
with [independent starts](ARROW_RESAMPLE.md) as an upper bound. Optimality
for sparse observations remains open.

The observer knows the integer tick count even when it skips a read. No
reset, independent phase draw or knowledge of the loop contents is used.
Measured bits, elapsed ticks, working memory and computation are different
resources. This construction charges only the first two.

## Schedule

Let c = 156 and k = 12(ceil(log₂ P)+11). Assume k ≤ P+c, otherwise use
the continuous test. Set L = P+c−k and choose a positive integer stride B.
Use zero-based half-open intervals, clipped to [0,P+c).

* Read [0,B+k).
* Read k bits starting at every positive multiple of B up to L.
* Read the last k bits starting at L.

For each candidate period d from 1 to P use the following comparison.

* If d ≤ L, put t = min(L, (floor(d/B)+1)B). Compare the k bits starting
  at t with those at t−d. The latter start lies in [0,B].
* If d > L, compare the suffix beginning at d with the equally long prefix.
  The suffix lies inside the final burst.

Declare a loop if any comparison matches. A true period always matches,
regardless of phase. The read count is at most B+k+(floor(P/B)+1)k.
Taking B near √(Pk) gives the claimed order.

## Why random clips rarely pass

For a fixed d the second string has length s = min(k,P+c−d). Its value
under a match is determined by observations strictly before t (take t=d
in the suffix case). Even for d < s, the earlier d bits determine all
s required bits by periodic continuation. Condition on the entire past
and the current word and offset at t in the stationary fair word model.
After at most twelve remaining bits, fresh independent prefix-free words
begin. A match forces at least floor((s−12)/12) of their choices.

Full comparisons contribute at most P × 2^(1−k/12) ≤ 1/1024 to the union
bound. The shorter comparisons have distinct lengths starting at c.
Grouping these lengths in twelves gives at most 24 × 2^(-12). The total
is at most 7/1024. The [blind lower bound](ARROW_BLIND.md) still precludes
uniform advantage within P−10 positions since the full record contains
every sparse transcript.

For P = 2¹⁰⁰ take B = 2⁵⁵ and k = 1332. Fewer than 10¹⁷ reads suffice over
roughly 1.27 × 10³⁰ tick positions. The example is a resource comparison.

## A lower bound on reads for one-sided tests

Consider any deterministic strategy that never rejects an actual loop,
including strategies choosing future read times from earlier answers.
On a transcript declaring the reference, each d from ceil((P+c)/2) to P
must have two observed unequal bits at indices congruent modulo d.
Otherwise assigning observed bits to their residue classes and filling
the rest arbitrarily produces a d-periodic loop giving exactly that
transcript. Adaptivity preserves this argument by induction on reads.

The span is shorter than 2d in index differences, so each such unequal
pair witnesses just one candidate, its exact distance. With z zeroes and
o ones there are at most zo ≤ (z+o)²/4 witnesses. Thus a rejecting
transcript needs at least 2√(P+1−ceil((P+c)/2)) reads for P ≥ c.
This leaves a factor of order √log P between the bounds. The completion
argument uses arbitrary binary loops, not a restriction to legal word loops.

[Lean](ArrowSparse.lean) checks grid coverage, the offset identity, the
large-period distance lemma, mismatch count and example arithmetic.
[Audit](check-arrow-sparse.sh). [Tests](test_arrow_sparse.py) check schedules,
every loop through period twelve in a small example, all partially observed
eight-bit strings and the numerical bounds. Probability and adaptive
completion arguments are on paper.

[An autonomous reversible timer](ARROW_TIMER.md) prices the phase memory needed to schedule sparse paired reads.
