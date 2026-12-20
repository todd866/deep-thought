# One phase question chosen from the readings

The [fixed gain sensor](GAIN_SENSOR.md) must distinguish six categories
to recover the last three input bits from write eleven onward. If the
observer sees the register pair first, one yes-or-no question about the
phase-derived gain suffices. Sometimes no question is needed.

## A concrete ambiguity

The final registers (0.94, −0.94) can arise at write 15 with suffix
111 or write 20 with suffix 011. The [collision proof](UNCLOCKED_MEMORY.md)
shows why zero phase questions cannot guarantee success. For these
readings ask whether the gain is below (r(15)+r(18))/2, approximately
0.99830517. Yes gives 111. No gives 011. Bits here are in writing order.

## The rule for arbitrary readings

[AdaptiveRead.lean](AdaptiveRead.lean) numbers a triple by giving the newest
bit weight four, the previous bit weight two and the oldest bit weight one.
Compute Z = 27(x−y)/2. For each candidate number and phase category,
bound Z from below by using the earliest compatible age, a zero prefix
and the maximum downward noise allowance. These lower bounds increase
with the category.

1. Using the earliest category, choose the largest candidate whose lower
   bound fits Z. The true number is this candidate or its predecessor.
2. Find the first phase category where the candidate's lower bound exceeds
   Z. If there is none, keep it. Otherwise ask whether the measured gain
   lies below the edge entering that category.
3. Keep the candidate on yes and subtract one on no.

The proof checks all eight triples across the six categories and all
admissible prior histories. The same strict gain error bound applies,
approximately 0.00131731. At equality even the full readings and measured
gain can be ambiguous.

## What the bit count includes

The one bit is the answer from the gain sensor. The decoder already has
exact register readings. Selecting a threshold requires access to those
readings and one of five calibrated boundaries. A remote sensor may need
a separate request identifying the boundary. No reduction in total
communication, processing cost or energy is assumed.

The [executable decoder](adaptive_read.py) accepts a comparison callback.
The [tests](test_adaptive_read.py) check boundary points and interiors of
the decision regions for ages 11 through 36. Lean covers every later age.
Run `sh atlas/check-adaptive-read.sh` and `sh atlas/check-tests.sh -p test_adaptive_read.py`.
