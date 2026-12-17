# What is a longer run worth?

In the [four-reading game](SQUARE_COMPASS.md), resetting the initial angle and alignment every four readings costs at least 2,676,204 readings for 75% source identification with equal priors. Give the readers one uninterrupted run instead. **2,048 readings suffice**, even with an unknown initial angle and only local measurements followed by pooling the outcomes. This compares two observation budgets. The second requires a stable oscillator over many cycles. Neither number is asserted optimal.

Hold radius R and angular speed fixed for the run, with speed known and nonzero. Each reading uses a fresh preparation independent of the others given the path and label. Measure Y on A, Y on C and X on D. On the logical basis 00,11 the last two act together as Y. From the [sign law](SQUARE_REPEAT.md), the probability of a negative product is (6 + R sin θ)/10 at phase θ, independent of the label.

Sample n = 1024 times at whole periods and n times a quarter turn later, interleaving both groups. Let k and l count negative products in the two groups. Then (10k/n − 6, 10l/n − 6) estimates the sine and cosine components of the same phasor. Guess steady if the estimated length lies in [0.34, 0.86] and intermittent otherwise.

| True radius | Correct classification, lower bound for every angle |
|---|---:|
| 0 | 91.56% |
| 1/√2 | 77.91% |
| 1 | 79.55% |

## Integer certificate

Run `python3 -B models/square_dwell.py`. The [calculation](square_dwell.py) covers the first quadrant with (1−t², 2t)/(1+t²) on 128 equal intervals of [0,1], then takes all sign choices. Both coordinates are monotone there. Bracket the radius by integer square root at scale 10⁸. This encloses each binomial parameter independently.

For each count its probability is unimodal in the parameter, so the smaller endpoint mass bounds it below throughout the interval. To compute endpoint masses, give a mode relative weight 10¹⁵ and recurse outwards by adjacent probability ratios, rounding down. Each ratio is at most one. Each of the n+1 weights therefore loses at most n units. Divide by the sum plus n(n+1), rounding down again at scale 10¹⁵. Multiply the two lower envelopes and sum over correct count pairs only. For intermittent runs subtract the annulus mass from the envelope total, which can be below one. The [tests](test_square_dwell.py) check small distributions directly and reproduce the three bounds.

Here all the information used by the decision rule is classical after measurement. The gain comes from repeatedly sampling a common trajectory. It supplies no violation of the magic square bound and makes no inference about a physical origin of time.

[Paired timing errors](SQUARE_JITTER.md) give a finite robustness bound and a sharp limit to identification.
