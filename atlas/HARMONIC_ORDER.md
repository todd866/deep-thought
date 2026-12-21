# When can one oscillator fill an entire phase array?

[Lean proof](HarmonicOrder.lean) · [Exact arithmetic checks](test_harmonic_order.py)

A phase x on the unit circle is read through d positive integer harmonics.
Each output is h x modulo one. Can we choose q^d input phases so every
pair differs by at least 1/q turn in some output? This is full capacity
because partitioning each circle into q equal arcs gives only q^d boxes.
Input phases may be placed anywhere. Resolution q is an integer at least 2.

## Exact test

For each pair of readings with orders a and b, divide both by gcd(a,b).
**At least one reduced order must be divisible by q.** All pairs passing
is necessary and sufficient, in any finite dimension. This replaces the
[regular grid requirement](HARMONIC_TOWER.md) when the inputs are free.

For orders 8 and 9, resolution 2 permits all four states, resolution 3
permits all nine, and resolution 6 forbids 36. These are separately
chosen input sets. At six, the output box bound allows 36 and the
[bandwidth bound](HARMONIC_GRID.md) allows 54. The obstruction is that
the factor 2 favours order 8 and the factor 3 favours order 9. Both
factors must favour the same order. This concerns filling capacity,
not a reduction in the absolute number of distinguishable states as
precision improves.

## Why a pair test suffices

Write a ≺ b if q divides b/gcd(a,b). Each such step strictly increases
the largest exponent m for which q^m divides the order. Indeed, after
cancelling the gcd, the reduced a is coprime to q. Thus, if every pair
passes, the orders can be ranked with all the comparisons pointing up.

For each order a take the product M of a/gcd(a,b) over all higher orders
b. It is coprime to q. The input increment M/(qa) has two properties.

* Reading a sees M/q, of exact order q on the circle.
* Each higher reading sees a whole number of turns.

Add these increments with digits from zero through q−1. For two different
digit strings take the highest differing digit. All higher digits agree,
and its reading ignores every lower digit. That reading separates the two
inputs by at least 1/q. This constructs a full code from the pair tests.

## Why each pair is necessary

Hold all other output bins fixed. Full capacity leaves q² states in this
slice. By [the two-coordinate phase condition](PHASE_LOCK_GRID.md), every
pair agrees in at least one coordinate after multiplying the phases by q.
For two equivalence relations covering every pair, one relates the entire
set. Hence one reading, say b, is aligned on a single rotated q-grid.

Fix one of its bins. The q states there agree exactly in b. Their a
readings form a full equally spaced circle. Thus some input difference
t has b t = 0 and a t = 1/q modulo one. Multiplying the latter equality
by b/gcd(a,b) forces this reduced order to be divisible by q.

The result is a constraint on possible readouts with designed inputs.
It gives no dynamics for how a physical oscillator would select the
code, and no claim of first discovery in the literature.

Run `atlas/check-harmonic-order.sh` for six statements, including the
classification and both composite examples. Run
`python3 -B -m unittest atlas/test_harmonic_order.py` for direct checks
of the constructed phase distances. The tests cover all 250 compatible
triples of distinct orders from 1 to 16 across q = 2 through 7 in both
ascending and descending order. The impossibility direction rests on Lean.
