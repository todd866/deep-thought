# How close together must two readings be?

Use [the moving population model](LAG_TRACKING.md). Each threshold t reports the sum of max(x−t,0) over the current population, with absolute error at most ε. The task is one comparison for the (k+1)st largest value x. A high result certifies x > a, a low result certifies x < b. Either is valid inside (a,b).

**Two readings.** Read a then b, with b > a. If the sum of absolute movements of matched entries is at most D, the comparison is reliable for the first state when

    b−a > 4ε + 2D.

Each entry contributes at most its movement to the change in the sum at b. Thus the observed drop differs from the same-state drop by at most 2ε+D. Compare it to (k+½)(b−a). For a total speed bound V > 0, a sufficient sampling interval is less than (b−a−4ε)/(2V), provided the numerator is positive.

**Three readings.** Read a, b, a and average the two outer readings before subtracting the middle one. Let C bound the absolute second difference of the true sum at a across the three states. The comparison now targets the middle state and is reliable when

    b−a > 4ε + C.

With equally spaced samples, linear drift of the summed response cancels exactly. Linear motion of individual entries need not imply this if they cross the threshold. Under only a movement bound D per step, C can reach 2D. The extra reading helps when the time course has additional structure.

## An exact example

Use a = 2 and b = 4. Each triple below is a population of three. Observe only the indicated threshold at each instant.

| Median | First state | Middle state | Last state | Readings |
|---|---|---|---|---|
| 2 | (0,2,6) | (0,2,5) | (0,2,4) | 4, 1, 2 |
| 4 | (0,4,4) | (0,4,5) | (0,4,6) | 4, 1, 6 |

The first two observations coincide. Averaging the outer readings gives drops of 2 and 4 against a decision boundary of 3. If each population instead returns to its first state, both records become (4,1,4). Their medians still differ.

## Scope of the sharpness claim

At equality in each bound, [Lean](LagSkew.lean) constructs identical reports with opposite required decisions for three entries, sufficient to rule out a universal guarantee from those readings. The examples allow enough amplitude range for the top entry and keep the median fixed. The bounds concern one comparison, without a prior on the population. They do not specify an optimal sampling protocol over many rounds.

Run `sh atlas/check-lag-skew.sh` and `python3 -B -m unittest atlas.test_lag_skew` for [exact examples and checks](test_lag_skew.py).
