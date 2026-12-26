# What survives when the start marker disappears?

Observe one [transfer](ORDER_TRANSFER.md) of n−1 bits. Keep the 3n successive
reply indicators in their forward order, join the ends and discard the
starting position. The number of steps and their direction remain available.
This is an observation convention on one pass. Repeating the loaded machine
would generally change the next pass.

## Exact classification

Write the message in arrival order and prepend 1. Call this word w.
Encode 1 by 100 and 0 by 001. Moving the first symbol of the resulting
string to the end gives precisely the observed reply trace. Lean stores
the input newest first, so its frame function reverses it before prepending 1.

[Theorem classify](CircularOrder.lean) shows that rotating a trace by t steps
gives another valid trace exactly when t = 3k and rotating w by k places
gives the other frame. A shift of one step after whole blocks would place
a middle zero where the leading one must be. A shift of two is a shift of
one in the opposite direction. Thus the trace fixes the three-step phase
even when the start of the message is ambiguous.

Every binary word containing a one can be rotated to start with one.
Consequently distinguishable circular records correspond to all binary
necklaces of length n except the all-zero necklace. For example, messages
01 and 10 give equivalent rings. Their marked records differ.

## Counting consequences

A rotation by j fixes exactly 2^gcd(n,j) words since each cycle must
be constant. Each orbit contributes n pairs of a word and a fixing
rotation. Dividing the total by n and removing the all-zero orbit gives

    N(n) = sum over 0 ≤ j < n of 2^gcd(n,j) / n − 1.

For n = 40 this gives **27,487,816,991** distinct rings from 549,755,813,888
marked messages. Choosing one representative per ring permits 34 whole
bits of fixed-length data without a start marker. Uniform random messages
do not in general give uniform rings.

If w has h ones and s rotations fixing it, its ring admits h/s distinct
marked messages. Exactly h shifts put a one first, each distinct result
occurring s times. For n ≥ 2 the largest ambiguity is n−1, attained with a
single zero. A word of all ones gives only one message despite n origins.

The classification is formalised. The counting arguments above are paper
derivations. Run `atlas/check-circular-order.sh` and
`python3 -B atlas/test_circular_order.py`. The tests enumerate every message
and offset through n = 11 and evaluate the counting formula at n = 40.
