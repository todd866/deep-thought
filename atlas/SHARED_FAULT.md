# Identical pair statistics, different computational limits

Use the [balanced direction task](NOISY_DIRECTION.md). At each boundary
a controller writes a binary vector. A random error vector flips some
coordinates. The fault law is known, independent of the input, and
drawn afresh at every boundary. Cells within a vector may be dependent.
Persistent private storage is restricted to this one use of the panel.
The controller can still see every named record bit.

Two populations have exactly the same single-cell and two-cell fault laws.
Every cell flips with probability 49%. Every distinct pair of flip
indicators has Pearson correlation 2/2499, about 0.00080032.

| Shared regime drawn at each boundary | Exact minimum cells for uniform sampling |
|---|---:|
| 2/3 chance of 50% errors, otherwise 47% | No finite panel |
| 8/9 chance of 49.5% errors, otherwise 45% | 1,017 |

Within each regime the errors are independent. The regime itself is
hidden. These are synthetic populations. The contrast shows that
measuring every pair need not settle whether scaling a population works.

## A sharp worst-case correlation ceiling

Suppose the common flip probability q lies strictly between 1/3 and 1/2.
Let b = 1−2q and let ρ ≥ 0 bound the Pearson correlation of each pair.
Define c = b² + (1−b²)ρ. There is a finite size sufficient for **every**
such law, allowing calibration for each law, exactly when

    ρ < 2b²/(1−b²).

Below this ceiling a sufficient panel size is

    n ≥ (1−c)/(3b²−c).

This is a sufficient size, with no claim of optimal finite constants.
For q = 0.49, zero pair correlation gives 1,250 cells by this bound.
Full independence gives the sharper exact count 465. At correlation
ceiling 0.0004 the sufficient size is 2,498. At 0.0008 it is 3,121,251.

### A decoder using only two moments for its guarantee

Write the same sign in every cell. For a positive input let S be the
mean received sign. Each sign has mean b and its product with a different
sign has mean at most c. Therefore

    E S = b,       E S² ≤ c + (1−c)/n ≤ 3b².

For negative input the whole received vector has the opposite law.
Randomly report a sign whose conditional mean is the clipping of 2x
to [−1,1], where x = S/(3b). This odd function is at least 2x−x²
on the entire real line. Its mean for positive input is at least
2/3−1/3 = 1/3. Symmetry gives equal directional error at most 1/3.
The [correction rule](NOISY_DIRECTION.md) adds the calibrated amount
of randomness to reach exact uniformity. The moments alone need not
specify that final correction.

### Why equality already allows failure

At the ceiling draw a common sign bias Z equal to zero with probability
2/3 and to 3b otherwise. Conditional on Z use independent flips with
probability (1−Z)/2. Then E Z = b and E Z² = 3b². This same example
is permitted under every larger correlation ceiling.

The zero-bias regime gives the same output distribution for every
input word. In the other regime all words have positive probability
since 0 < 3b < 1. Thus even the best two inputs have output total
variation strictly less than 1/3 for every finite panel. By the
[necessary channel condition](NOISY_DIRECTION.md), no encoding,
decoding or choice of visible labels can recover exact uniformity.
The obstruction is exact. Error can approach the threshold in the
limit, so this does not imply a fixed gap for approximate sampling.

## Verifying the two examples

The second law uses Z = 1/100 or 1/10 with weights 8/9 and 1/9.
Both laws have E Z = 1/50 and E Z² = 3/2500. For binary errors those
moments fix the full pair distribution.

For mixtures with nonnegative biases, repeated opposite input words
and majority decoding attain the largest output total variation.
For each fixed regime this follows from the independent-cell result.
Mixture total variation is at most the weighted average of the separate
maxima. The same input pair and majority decision region attain all
of them simultaneously, hence also attain that average. Ties are fair.
For the second law the exact weighted binomial tail exceeds 1/3 at
1,015 cells and is below 1/3 at 1,017. Even sizes repeat the preceding
odd error, and adding observations cannot worsen an optimal decision.

[Lean](SharedFault.lean) checks the clipped witness, oddness, expectation
bound, panel inequality, mixture moments and strict contrast cap.
The probability reductions are on paper. [Audit](check-shared-fault.sh).
[Tests](test_shared_fault.py) verify the exact thresholds and compare
small panels against all input differences. [Calculator](shared_fault.py).

[Arbitrary measurement order](FAULT_ORDER.md) extends the pair example and bounds the required population size.
