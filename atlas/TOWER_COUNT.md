# How much of an infinite phase space fits in a finite record?

Freeze the payload of [Phase Tower](PHASE_TOWER.md) at one constant value.
Let W(n) count distinct sequences of n complete frames, with starting
counter and angles unknown. For k ≥ 1 the exact count is

    W(2ᵏ) = 3 · 2ᵏ · ∏_{i=0}^{k−1} (2ⁱ+1).

| Frames | Possible records | Bits for a fixed-width index |
| ---: | ---: | ---: |
| 2 | 12 | 4 |
| 4 | 72 | 7 |
| 8 | 720 | 10 |
| 16 | 12,960 | 14 |
| 32 | 440,640 | 19 |
| 1,024 | 514,400,511,971,174,400 | 59 |

These are support sizes. The records need not be equiprobable. In fact
**one orbit starting at counter 1 with every angle zero visits all of them**.
There are no random payload bits in this calculation.

## Count the choices

A level visited m times gives m+1 possible wrap strings. Its cumulative
wraps through visit j are floor(x+jα) for x in [0,1). Each j from 1 to m
places one distinct cut at the fractional part of −jα by irrationality.
Between cuts all prefix sums are fixed, and crossing a cut increases one
of them. The half-open cells give precisely m+1 strings.

A frame distinguishes both its tag and its wrap bit. For two frames one
index is odd (tag zero), while the even index can have either tag. All
three tag pairs 00, 01, 10 admit all four wrap pairs from different levels.
Thus W(1)=4 and W(2)=12. This base case is independent of the particular
irrational slopes.

For n ≥ 3 let a=floor(n/2), b=ceil(n/2). Split frames by index parity.
Odd indices are the lowest level. At even indices divide the counter by
two. The upper stream is another tower with the first slope removed and
tags complemented. Conditional on the parity, the two streams can be
chosen independently. Their counts multiply. The parity cases are disjoint
because any branch with at least two even indices contains a level-one
index and hence a tag one. A tag one pins the even positions. For n=3
the branch with just one even index could have no tag one, in which case
the other branch cannot match it. This proves by induction, for every
tail of the slope list,

    W(n) = (a+1) W(b) + (b+1) W(a).

At dyadic lengths each doubling multiplies the count by 2(2ᵏ+1).
Frame encoding is injective, so the count transfers to aligned bits.

## One orbit suffices

Fix a legal finite address pattern with maximum level h. Its first counter
residue modulo 2^(h+1) fixes all these levels. Revisit that residue every
2^(h+1) frames. Between visits each relevant angle advances by 2^(h−i)αᵢ
modulo one. These finitely many increments are rationally independent
together with one by the prime argument in Phase Tower. The average of
each nonconstant integer Fourier mode along the visits tends to zero by
the finite geometric sum formula. By trigonometric approximation this
orbit visits every open box. Each requested wrap string has a cell with
nonempty interior, so the joint choices actually occur, even from zero
angles. This gives no practical upper bound on the waiting time.

## More than any fixed power, below positive entropy

Factoring 2ⁱ out of each product term leaves a correction with bounded log
since Σ2⁻ⁱ converges. Hence

    log₂ W(2ᵏ) = k(k+1)/2 + O(1).

Monotonicity sandwiches intermediate lengths between adjacent powers of
two. For raw N-bit clips, frame length L is fixed. Aligned prefixes give
at least W(floor(N/L)) possibilities for N ≥ L, while choosing a starting
offset and covering the clip gives at most L W(ceil(N/L)+1). Thus the log
support is asymptotic to (log₂ N)²/2. The entropy per bit tends to zero,
even though no fixed polynomial bounds the number of distinguishable
histories. This is a statement about this encoding, not a universal test
for infinite dimension or a measure of the cost of generating one orbit.

[Lean](TowerCount.lean) checks parity splitting when a tag is seen, the
base pair count, product recursion, example count and exponent bounds.
[Audit](check-tower-count.sh). [Exact counter](tower_count.py) and
[tests](test_tower_count.py) compare direct enumeration through 13 frames
and the product through 80 doublings. The cut, orbit and asymptotic
arguments are on paper.

[Predictive memory](TOWER_MEMORY.md) bounds the state shared by adjacent blocks even for stochastic generators.
