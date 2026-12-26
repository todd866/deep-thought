# Can a record tell us which way it ran?

Take one [circular reply record](CIRCULAR_ORDER.md) with no start marker.
Keep adjacency and step spacing. Allow either reading direction. Lean proves
that **every unrestricted message admits a valid backward reading**. A
known restriction on the source can let a reader infer the intended direction.

## How the ambiguity works

A frame consists of a leading one followed by the message in arrival order.
Its triples 100 and 001 are reverses of each other. Reversing the ring thus
reverses the order of frame bits and complements every bit. For a mixed
frame the result contains a one, so it can be rotated to another valid frame.
The all-ones frame yields an equally spaced pulse train that reads the same
backwards up to rotation. Its formal complement, all zeros, is excluded.

For instance, frames 110 and 100 give opposite readings of the same ring.
Require both symbols and a strict majority of ones. Only 110 qualifies.
The clock direction in this example comes from a shared convention about
allowed messages. A statistical preference alone gives no exact guarantee.

## How many records can specify direction?

Suppose there are D distinct oriented rings and F are unchanged by reversal.
A reader who needs to recover both message and direction can use at most
(D−F)/2 messages. Exclude every fixed point and select one member of each
remaining pair. Choosing the lexicographically smaller canonical rotation
attains the bound. If direction need not be inferred, retain the fixed
points too, giving (D+F)/2.

For n blocks, D is the number of binary necklaces minus one. To count F,
sum the fixed words of the n reflections followed by bit complementation.
A fixed position is impossible. For odd n every reflection has one. For
even n half the reflections pair all positions, giving 2^(n/2) words each.
Every invariant necklace contributes n word/reflection pairs by orbit and
stabilizer counting. Add the exceptional equally spaced ring. Thus F is 1
for odd n and 1 + 2^(n/2−1) for even n.

| n = 40, no start marker | Available messages |
|---|---:|
| Direction supplied | 27,487,816,991 |
| Direction unknown and unnecessary | 13,744,170,640 |
| Direction must also be recovered | 13,743,646,351 |
| Mixed strict-majority code | 12,020,824,565 |

For the last row, remove both constant necklaces and all balanced ones,
then take half. A rotation with g cycles of equal length fixes exactly
choose(g,g/2) balanced words for even g and none for odd g. Average over
rotations. Both direction codes support 33 whole bits, against 34 with a
supplied direction.

[TimeDirection.lean](TimeDirection.lean) proves the reversal rule, constant
case, majority criterion and generic optimal selection for a finite ordered
set with an involution. The necklace enumeration and numerical application
are paper calculations checked by Python. Run `atlas/check-time-direction.sh`
and `python3 -B atlas/test_time_direction.py`. The tests exhaust n through 12.
This is a statement about inference from a trace. It assumes a step order
and says nothing about entropy production or the physical direction of time.
