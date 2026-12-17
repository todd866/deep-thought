# The first return can reveal the direction of phase drift

In the [oscillator bank](SQUARE_ROTATIONS.md), compare two preparations differing only in the switch of block $d\ge N\ge2$ of the [countable detector](SQUARE_RATES.md). Initialise afresh for each run. Let $h$ be the signed displacement in turns per return to one slot, so $h=N\delta$ modulo one in $[-1/2,1/2)$. For this block take $0<|h|$ smaller than every subinterval in either preparation.

**The earliest possible separation is tick $N$, and it requires three readings by that deadline.** The schedule $0,1,N$ works for arbitrarily small nonzero drift of either sign. If the sign is chosen fairly once per run and hidden, the difference vanishes for every schedule while the total displacement within each slot remains below the shortest subinterval. This is a statement about distributions. One observed word cannot establish the preparation.

## The separating word

Until the first return, all readings use independent slots. The two preparations match through $d$ fresh draws. Two readings through tick $N$ are either independent or taken at $0,N$. For the latter pair, conditional on the target index, the first hit has probability $q/2$, the word 11 has probability $|h|/2$ and 01 has probability $|h|$. These follow by intersecting translated intervals. All three are independent of the split.

For the gated schedule $0,1,N$, focus on 101. A positive displacement requires starting on the first subinterval and crossing into the second. This crossing occupies length $h$. The independent middle reading must miss the second subinterval of length $b$. Reversing the displacement interchanges the roles. Thus

$$P(101\mid i)=\frac{|h|}{2}\begin{cases}1-b_i& h>0,\\1-a_i& h<0.\end{cases}$$

The middle bit selects a direction even though it records a miss. As $a_i+b_i=q_i$ is fixed, the difference between preparations changes sign exactly on reversal. For the two equally weighted examples $(0.3,0.4)$ and $(0.5,0)$ at $N=2$, a drift of $1/20$ turn per tick gives probabilities $67/1600$ and $65/1600$. The difference is $1/800$ and becomes $-1/800$ on reversal. Here the target intervals each have length one half.

## Why the alternating block cannot cancel

Write $B=B_d$, $Q=B(2-1/d)$, $z_0=B^2/16$ and $z_1=B^2/8$. Increasing the product at rate $q$ increases the shorter length by

$$D(q)=\int_{z_0}^{z_1}(q^2-4z)^{-1/2}\,dz.$$

For $m=d-1$, the signed derivative $(-1)^m D^{(m)}(q)$ is at least $(z_1-z_0)m!/Q^{m+1}$ on $[B,Q]$. Indeed the integrand expands as $q^{-1}\sum_{j\ge0}\binom{2j}j(z/q^2)^j$. All signed derivatives have positive terms and the first term supplies the bound. Differentiation is uniform for fixed $m$ since $4z/q^2\le1/2$.

The change in the weighted shorter length on swapping is $2^{1-2d}\sum_{i=0}^m(-1)^i\binom mi D(B+iB/d)$. Repeated use of the fundamental theorem of calculus makes the sum the integral of the signed derivative over an $m$-cube of side $B/d$, evaluated at $B$ plus the sum of its coordinates. Consequently the absolute 101 gap is at least

$$\frac{|h|}{2}\,2^{1-2d}(B/d)^{d-1}(d-1)!\frac{B^2}{16Q^d}>0.$$

This fixes one block before bounding the drift. For fixed nonzero drift sufficiently late blocks violate the small-displacement assumption. The result is compatible with permanent tail ambiguity at rational drift.

## What sign averaging removes

For a tick deadline $T$, assume $\lfloor T/N\rfloor |h|$ is smaller than every subinterval of this block in both preparations. Consider all visits to a slot up to that deadline. Their phases lie along a directed arc shorter than $b\le a$ and shorter than the complement. Each slot's itinerary among the first interval, second interval and outside can cross at most one boundary. For arc span $s$ the three constant itineraries have lengths $a-s,b-s,1-q-s$. Each specified boundary crossing has length equal to the displacement between the two visits bracketing it. Thus every itinerary probability is affine in $a,b$ with coefficients independent of the index in this block.

Independence across the $N$ slots gives polynomial degree at most $N$ for every transcript, including schedules selected from previous answers. Reflection about the midpoint of the target interval reverses the drift and interchanges the two lengths after relabelling signs. Each slot starts uniformly and the initial target sign is fair. Averaging the two drift directions therefore symmetrises the polynomial. The block's matched mixed moments through degree $N$ force equality of the entire averaged transcript laws. A direction fixed across multiple runs is a different experiment.

[Exact interval integration and radical bounds](square_direction.py) and [tests](test_square_direction.py) check the example against direct phase grids, the sign-averaged laws for two schedules, and the analytic lower bound for blocks 2 through 14. These calculations concern relative drift and controlled observation. They imply no microscopic irreversibility.

[Paired oscillator banks](SQUARE_MEMORY.md) can recover both magnitudes when an unknown drift process makes every single-bank transcript law ambiguous.

[Lean](SquareDirection.lean) checks the reversal of the signed difference, the ordering after multiplication by a positive width and cancellation for a mixture of opposite directions in common integer units. The interval geometry remains a written argument.
