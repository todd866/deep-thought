# How much can a perfectly oriented six-bit record say?

In the [stationary binary clip problem](ARROW_BRANCH.md), five bits of context
force zero entropy rate if every clip must identify playback direction. At six
bits the **maximum Shannon entropy rate is 0.384524385… bits per update**.
This improves the earlier example's 2/13. It quantifies the room for fresh
information in the record. A stationary random source need not have an
external sender.

## An optimal source

Start at the suffix 11010. Append the following pieces in order, with each
bracketed piece optional.

    [10] [0] 011 [1] 010

All eight routes return to 11010 for the first time at their end. No six-bit
edge in their union occurs backwards. This remains true across joins since
each route starts from the same suffix.

Let r be the unique positive root of

    P(r) = r⁶(1+r)²(1+r²) = 1.

The polynomial increases strictly from zero to infinity. Choose each route
w independently at each return with probability r^|w|. Equivalently include
each optional piece of length j independently with probability r^j/(1+r^j).
Shorter routes are more frequent. The entropy of a route is exactly
−log₂(r) times its mean length.

For a stationary origin, draw the containing route with probability
proportional to length times route probability, then choose a uniform
position in it. Use ordinary independent routes on either side. Each
position of w has mass r^|w| divided by the mean length, so shifting one
step preserves the law. The state (route, position) generates new entropy
only at returns, whose frequency is reciprocal mean length. Reading the
bits loses at most bounded boundary information since all complete routes
are delimited by 11010. Hence the bit rate is −log₂(r). The two-sided shift
on these histories is invertible even though the displayed clips reveal
their orientation.

## Why no stationary source can do better

Use five-bit suffixes as vertices and six-bit words as directed edges.
Stationarity balances positive edge flow at every vertex. Following positive
edges until a vertex repeats and subtracting the smallest flow around that
cycle decomposes the flow into simple cycles. Each subtraction removes at
least one edge. Perfect orientation forbids an edge together with its
reverse, including a palindrome.

The [exhaustive certificate](test_arrow_capacity.py) starts every simple
cycle at its least vertex, extending by both bits without repeating a vertex
or admitting a reversed pair. It finds 20 cycles. It enumerates all maximal
mutually compatible families by increasing cycle index. Every possible
support lies inside one of these 18 unions. Every simple cycle of such a
union is already in the family by maximality.

For a union with adjacency matrix A the number of length-n paths is the sum
of the entries of Aⁿ. Its exponential growth rate is the spectral radius ρ
(by the matrix norm formula). Block entropy is at most the log of the path
count, hence entropy rate is at most log₂ ρ, even with unlimited memory.

Expand det(I−zA) by permutations. Each collection of vertex-disjoint simple
cycles contributes z to the power of their total length with a minus sign
per cycle, counting the empty collection as 1. By Perron–Frobenius the first
positive zero is 1/ρ.

* Sixteen families have three cycles each, of length at least six. No three
  are vertex-disjoint. Pair terms are nonnegative. On [0, 0.77] the
  determinant is at least 1−3(0.77)⁶ > 0.
* The other two families are the eight routes above and their reversals.
  Each family shares a vertex, so its determinant is exactly 1−P(z).
  Its first positive zero lies between 0.76603149 and 0.76603150.

Thus the rate is attained and the only maximal supports attaining it are
the two orientations of the same graph. This concerns noiseless playback
with a known source law. It does not determine the thermodynamic cost of
maintaining a physical clock.

[Lean](ArrowCapacity.lean) checks the eight distinct choices, first returns,
reversal exclusion, polynomial expansion, root bracket and sparse bound.
[Run the axiom check](check-arrow-capacity.sh). The catalogue is checked by
Python. The stationary source, determinant argument and entropy proof are
on paper.
