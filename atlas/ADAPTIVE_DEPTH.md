# Trading local exchanges for repeated measurements

Start with two equally likely configurations differing only in the root
sign of the [complete phase tree](DEPTH_FRONTIER.md). A preparation can
move that difference down at most b edges. Read the prepared pair with
the [two-point sensor](ROOT_COIN.md), drawing fresh noise on each round.

| Exchanges allowed | Minimum readings for 75% accuracy, D = 10 |
|---:|---:|
| 5 | 121 |
| 6 | 29 |
| 7 | 7 |
| 8 | 3 |
| 9 | 1 |

The table uses exact binomial arithmetic. Repeatedly reading the best
fixed preparation is optimal even if the experimenter can choose a new
preparation after each sign, subject to the same depth limit on every
round. The limit applies to total accessible depth from the original
root. Giving each round more moves from the previous position would
change the problem.

## Why feedback cannot improve the result here

Write S = (2ᵐ−1)/2ᴰ with m = b+1 ≤ D. The geometric bound caps the
sensor bias at S for input distance two. The leftmost path attains S.
A sign with bias s agrees with the true sign with probability (1+s)/2.
A weaker reading can be simulated by randomly flipping the strongest
reading with probability (1−s/S)/2 when S is positive.

[Lean](AdaptiveDepth.lean) proves the comparison directly. A decision
tree selects any bias from zero to S at each node. Its branches carry
the unnormalised weights of the two hypotheses. For each possible
suffix of maximal-strength reports, the summed minimum of the two
weights can only increase if the first reading is weakened. Induction
gives optimality for arbitrary starting weights and any fixed horizon.

With equal priors this gives the exact error from the independent
maximal-bias experiment. At least 1/(4S²) reports are necessary for
75% accuracy and 3/S² suffice, rounding up. Thus for m ≥ 1 the sample
cost scales as 4^(D−m) up to constant factors. The numerical thresholds use
majority vote, counting tied votes as half correct under equal priors.

The result assumes a known pair, symmetric binary reports, fresh
conditional noise and a fixed number of reports. It prices neither
physical energy nor the cost of finding an unknown signal.

Run `sh atlas/check-adaptive-depth.sh` and
`sh atlas/check-tests.sh -p test_adaptive_depth.py`.
